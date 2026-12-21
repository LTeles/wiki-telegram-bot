import os
import tempfile
import json
import time
import queue
import threading
import re
import difflib
import unicodedata
import html
import ipaddress
import secrets
import math
import base64
import hashlib
import fcntl
import socket
from html.parser import HTMLParser
from http.cookies import CookieError, SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from datetime import datetime, timezone, timedelta
from statistics import median
from collections import Counter, defaultdict
from urllib.parse import quote, parse_qs, urlparse, urlencode
from zoneinfo import ZoneInfo

import requests
import urllib3
from urllib.parse import urljoin
from sseclient import SSEClient

DATA_DIR = os.environ.get("TOOL_DATA_DIR", "/data")
os.makedirs(DATA_DIR, exist_ok=True)

def data_path(filename):
    return os.path.join(DATA_DIR, filename)

# =========================================================
# CONFIGURAÇÃO
# =========================================================

BOT_VERSION = "4.2.39"
BOT_BUILD = "4.2.39-telegram-wiki-report-list"

TELEGRAM_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN")
TELEGRAM_CHANNEL = os.environ.get("TELEGRAM_CHANNEL_ID", "@ptwiki")

if not TELEGRAM_TOKEN:
    raise RuntimeError("TELEGRAM_BOT_TOKEN não configurado.")

TELEGRAM_API = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}"

WIKIMEDIA_STREAM = "https://stream.wikimedia.org/v2/stream/recentchange"
WIKIPEDIA_API = "https://pt.wikipedia.org/w/api.php"

WIKIMEDIA_BOT_USERNAME = os.environ.get(
    "WIKIMEDIA_BOT_USERNAME"
)
WIKIMEDIA_BOT_PASSWORD = os.environ.get(
    "WIKIMEDIA_BOT_PASSWORD"
)

REVERT_RISK_API = (
    "https://api.wikimedia.org/service/lw/inference/v1/"
    "models/revertrisk-multilingual:predict"
)

# CoPE-B é apenas um sinal informativo em paralelo. A chamada ocorre somente
# para edições que já passaram pelos critérios atuais para publicação; a
# resposta nunca entra no cálculo, nos limiares ou nas filas de risco.
COPE_B_API = "https://api.zentropi.ai/v1/label"
COPE_B_API_KEY = os.environ.get("COPE_B_API_KEY", "").strip()
COPE_B_LABELER_ID = os.environ.get("COPE_B_LABELER_ID", "").strip()
COPE_B_LABELER_VERSION_ID = os.environ.get(
    "COPE_B_LABELER_VERSION_ID", ""
).strip()
_cope_b_call_lock = threading.Lock()
_cope_b_retry_after_until = 0.0
_cope_b_consecutive_429s = 0
COPE_B_VANDALISM_POLICY = (
    "Avalie somente a diferença entre a versão anterior e a nova edição da "
    "Wikipédia em português. Responda positivo (1) apenas quando o conteúdo "
    "adicionado ou removido apresentar sinais claros de vandalismo: apagar "
    "ou esvaziar conteúdo útil sem justificativa aparente, inserir texto "
    "sem sentido, insultos ou ataques, spam ou propaganda, ou adulteração "
    "evidente para prejudicar o artigo. Responda negativo (0) para correções, "
    "contribuições plausíveis, alterações controversas ou de estilo, erros "
    "de boa-fé, conteúdo apenas mal referenciado ou mudanças cuja intenção "
    "não possa ser inferida da diferença. Não classifique como vandalismo "
    "somente porque a edição pode ser revertida, porque o editor é novo ou "
    "anônimo, ou porque a mudança não é perfeita."
)

HEADERS = {
    "User-Agent": (
        f"PtWikiVandalismTelegramBot/{BOT_VERSION} "
        "(https://t.me/ptwiki)"
    )
}


# Limite compartilhado entre threads para leituras da Action API. Não altera
# Telegram, EventStreams nem o limite independente de escrita (desativada).
# Ao receber 429, interrompe imediatamente novas consultas durante o cooldown;
# não faz retries em massa nem mantém o listener do Telegram bloqueado.
_wiki_read_lock = threading.Lock()
_wiki_next_read_at = 0.0
_wiki_cooldown_until = 0.0
_wiki_original_request = requests.sessions.Session.request


def _wiki_controlled_request(session, method, url, **kwargs):
    global _wiki_next_read_at, _wiki_cooldown_until
    from email.utils import parsedate_to_datetime
    from datetime import datetime as _datetime, timezone as _timezone

    is_action_api = (
        str(url).startswith("https://pt.wikipedia.org/w/api.php")
        and str(method).upper() == "GET"
    )
    if not is_action_api:
        return _wiki_original_request(session, method, url, **kwargs)

    # A trava protege somente a reserva de horário; nunca uma operação de rede.
    with _wiki_read_lock:
        now = time.monotonic()
        if now < _wiki_cooldown_until:
            raise requests.exceptions.HTTPError(
                "Wikipédia: HTTP 429; aguardando cooldown global de leitura"
            )
        reserved = max(now, _wiki_next_read_at)
        _wiki_next_read_at = reserved + 1.25
    if reserved > now:
        time.sleep(reserved - now)
    with _wiki_read_lock:
        if time.monotonic() < _wiki_cooldown_until:
            raise requests.exceptions.HTTPError(
                "Wikipédia: HTTP 429; aguardando cooldown global de leitura"
            )
    response = _wiki_original_request(session, method, url, **kwargs)
    if response.status_code == 429:
        retry = response.headers.get("Retry-After", "")
        seconds = 120.0
        try:
            seconds = float(retry)
        except (ValueError, TypeError):
            try:
                parsed = parsedate_to_datetime(retry)
                seconds = (parsed - _datetime.now(_timezone.utc)).total_seconds()
            except (ValueError, TypeError, OverflowError):
                pass
        seconds = max(60.0, min(seconds, 900.0))
        with _wiki_read_lock:
            _wiki_cooldown_until = max(_wiki_cooldown_until, time.monotonic() + seconds)
            _wiki_next_read_at = max(_wiki_next_read_at, _wiki_cooldown_until)
        print(f"⚠️ Wikipédia HTTP 429: leituras suspensas por {seconds:.0f}s (Retry-After respeitado).")
    return response


requests.sessions.Session.request = _wiki_controlled_request


# =========================================================
# ESCRITA NA WIKIPÉDIA — PREPARADA, MAS DESATIVADA
# =========================================================

# Trava deliberadamente hardcoded. Nesta versão não existe variável de
# ambiente capaz de habilitar escrita por acidente.
WIKI_WRITE_ENABLED = True

# Regra de segurança solicitada: mesmo quando a escrita for liberada numa
# versão futura, o bot somente poderá editar títulos iniciados exatamente por:
WIKI_ALLOWED_TITLE_PREFIX = "Usuário:TelesGramBot/"
WIKI_STATUS_TITLE = "Usuário:TelesGramBot/Status"
WIKI_STATISTICS_TITLE = "Usuário:TelesGramBot/Estatísticas"
WIKI_PATTERN_TITLE = "Usuário:TelesGramBot/Padrões de edições"
WIKI_ADJUSTMENTS_TITLE = "Usuário:TelesGramBot/Ajustes"
WIKI_HIGH_RISK_TITLE = "Usuário:TelesGramBot/Edições de alto risco"
WIKI_HIGH_RISK_HELP_TITLE = WIKI_HIGH_RISK_TITLE + "/Ajuda"
WIKI_HIGH_RISK_PANEL_STATUS_TITLE = WIKI_HIGH_RISK_TITLE + "/Estado da lista"
WIKI_HIGH_RISK_PANEL_STATUS_INTERVAL = 20 * 60
WIKI_HIGH_RISK_SUMMARY_TITLE = "Usuário:TelesGramBot/Resumo_edicoes_de_alto_risco"
WIKI_HIGH_RISK_ARCHIVE_PREFIX = WIKI_HIGH_RISK_TITLE + "/"
WIKI_HIGH_RISK_ARCHIVE_INDEX_TITLE = WIKI_HIGH_RISK_ARCHIVE_PREFIX + "Arquivo"
WIKI_HIGH_RISK_HEADER_TITLE = WIKI_HIGH_RISK_ARCHIVE_PREFIX + "Cabeçalho"
WIKI_HIGH_RISK_MANUAL_TITLE = "Usuário:TelesGramBot/Revisões manuais"
WIKI_HIGH_RISK_ENTRY_TEMPLATE_TITLE = "Usuário:TelesGramBot/Predefinição/Edição de alto risco"
WIKI_CREATE_ENABLED = True
WIKI_WRITE_INTERVAL_SECONDS = 21
# Intervalo global entre quaisquer duas edições do bot: garante no máximo
# três escritas em qualquer janela de 60 segundos, inclusive entre filas.
WIKI_GLOBAL_WRITE_INTERVAL_SECONDS = 21
WIKI_STATUS_INTERVAL_SECONDS = 6 * 60 * 60
WIKI_WRITE_QUEUE_FILE = data_path("wiki_write_queue.json")
WIKI_WRITE_CONTROL_FILE = data_path("wiki_write_control.json")
WIKI_WRITE_LOCK = threading.RLock()
STATUS_OPERATIONS_LOCK = threading.Lock()
STATUS_OPERATIONS_FILE = data_path("wiki_status_operations.json")
STATUS_WINDOW_SECONDS = 24 * 60 * 60
STATUS_NOTICE_LIMIT = 1000
GENERAL_PRIORITY_FACTOR = 0.90  # Redução geral de 10% na prioridade, sem alterar o Revert Risk.
WIKI_PENDING_PAGES_FILE = data_path("wiki_pending_pages.json")

# Relatórios que serão usados quando a publicação for futuramente ativada.
WIKI_DAILY_REPORT_PREFIX = "Usuário:TelesGramBot/Relatórios/Diário/"
WIKI_MONTHLY_REPORT_PREFIX = "Usuário:TelesGramBot/Relatórios/Mensal/"



# =========================================================
# LIMITES / INTERVALOS
# =========================================================

REVERT_RISK_THRESHOLD = 0.25
VANDALISM_THRESHOLD = 0.50
MAX_DIFF_CHARS = 6000

MAX_ACCOUNT_AGE_DAYS = 60
MAX_USER_EDITS = 50
USER_CACHE_SECONDS = 3600

STREAM_STALL_SECONDS = 120
STREAM_DEDUP_LIMIT = 16384

OBSERVATION_DURATION_SECONDS = 6 * 60 * 60
TEMP_WATCH_DURATION_SECONDS = 6 * 60 * 60
IGNORE_DURATION_SECONDS = 6 * 60 * 60

ABUSE_FILTER_POLL_SECONDS = 20
ABUSE_FILTER_USER_COOLDOWN_SECONDS = 5 * 60
ABUSE_FILTER_BATCH_LIMIT = 500

# Proteção contra flooding em surtos de bloqueios.
# Até 5 bloqueios/rebloqueios por minuto recebem alertas individuais.
# Do 6º em diante, os eventos individuais são suprimidos e uma única
# mensagem direciona ao registro de bloqueios.
MAX_BLOCK_ALERTS_PER_MINUTE = 5

# A mesma política é aplicada aos registros de proteção de páginas.
MAX_PROTECTION_ALERTS_PER_MINUTE = 5

POSTED_EDIT_CHECK_SECONDS = 10  # legado; pollers usam intervalos próprios
REVISION_STATUS_INTERVAL_SECONDS = 30
POSTED_EDIT_TRACK_SECONDS = 48 * 60 * 60
HIGH_RISK_FALSE_POSITIVE_WINDOW_SECONDS = 7 * 24 * 60 * 60

# Resumo periódico dos alertas ainda pendentes no canal.
PENDING_SUMMARY_INTERVAL_SECONDS = 2 * 60 * 60
PENDING_SUMMARY_MAX_ITEMS = 10
PENDING_COMMAND_PAGE_SIZE = 5
PENDING_RECONCILE_INTERVAL_SECONDS = 30 * 60
PENDING_PAGE_BATCH_SIZE = 50

# Patrulhamento: intervalo mínimo de 30s; sem consultas quando indisponível.
PATROL_REQUEST_INTERVAL_SECONDS = 30
PATROL_RECENTCHANGES_LIMIT = 500

# Reversões são verificadas em lote, reduzindo chamadas individuais.
REVISION_TAG_BATCH_SIZE = 50
DIRECT_UNDO_CHECKS_PER_CYCLE = 4
DIRECT_UNDO_RECHECK_SECONDS = 5 * 60

DETECTION_STATS_RETENTION_DAYS = 90
DAILY_REPORT_HOUR = 20
DAILY_REPORT_MINUTE = 5
REPORT_TIMEZONE = "America/Sao_Paulo"


# =========================================================
# ARQUIVOS PERSISTENTES
# =========================================================

WATCHLIST_FILE = os.environ.get(
    "WATCHLIST_FILE",
    data_path("watchlist.json")
)

OBSERVED_USERS_FILE = os.environ.get(
    "OBSERVED_USERS_FILE",
    data_path("observed_users.json")
)

POST_BLOCK_OBSERVATIONS_FILE = os.environ.get(
    "POST_BLOCK_OBSERVATIONS_FILE",
    data_path("post_block_observations.json")
)

TEMP_WATCHLIST_FILE = os.environ.get(
    "TEMP_WATCHLIST_FILE",
    data_path("temporary_watchlist.json")
)

IGNORED_USERS_FILE = os.environ.get(
    "IGNORED_USERS_FILE",
    data_path("ignored_users.json")
)

BOT_VERSION_FILE = os.environ.get(
    "BOT_VERSION_FILE",
    data_path("bot_version.json")
)

ABUSE_FILTERS_FILE = os.environ.get(
    "ABUSE_FILTERS_FILE",
    data_path("abuse_filters.json")
)

ABUSE_FILTER_STATE_FILE = os.environ.get(
    "ABUSE_FILTER_STATE_FILE",
    data_path("abuse_filter_state.json")
)

ABUSE_FILTER_TEST_OBSERVATIONS_FILE = os.environ.get(
    "ABUSE_FILTER_TEST_OBSERVATIONS_FILE",
    data_path("abuse_filter_test_observations.json")
)

POSTED_EDITS_FILE = os.environ.get(
    "POSTED_EDITS_FILE",
    data_path("posted_edits.json")
)
POSTED_EDITS_BACKUP_FILE = POSTED_EDITS_FILE + ".backup"

DETECTION_STATS_FILE = os.environ.get(
    "DETECTION_STATS_FILE",
    data_path("detection_stats.json")
)

PENDING_SUMMARY_STATE_FILE = os.environ.get(
    "PENDING_SUMMARY_STATE_FILE",
    data_path("pending_summary_state.json")
)

REVERSIBLE_ACTIONS_FILE = os.environ.get(
    "REVERSIBLE_ACTIONS_FILE",
    data_path("reversible_actions.json")
)


COMMUNITY_STATS_FILE = os.environ.get(
    "COMMUNITY_STATS_FILE",
    data_path("community_stats.json")
)

FALSE_POSITIVES_FILE = os.environ.get(
    "FALSE_POSITIVES_FILE",
    data_path("false_positives.json")
)

FALSE_NEGATIVES_FILE = os.environ.get(
    "FALSE_NEGATIVES_FILE",
    data_path("false_negatives.json")
)

WIKI_REPORT_PREVIEW_FILE = os.environ.get(
    "WIKI_REPORT_PREVIEW_FILE",
    data_path("wiki_report_preview.txt")
)


# =========================================================
# ESTADO EM MEMÓRIA
# =========================================================

watched_pages = set()
watchlist_lock = threading.Lock()

temporary_watched_pages = {}
temporary_watchlist_lock = threading.Lock()
temporary_watchlist_persist_lock = threading.Lock()

observed_users = {}
observed_users_lock = threading.Lock()
observed_users_persist_lock = threading.Lock()

# Observações automáticas agendadas para começar quando um bloqueio
# temporário terminar. Persistidas separadamente para sobreviver a
# reinicializações/redeploys.
post_block_observations = {}
post_block_observations_lock = threading.Lock()
post_block_observations_persist_lock = threading.Lock()

ignored_users = {}
ignored_users_lock = threading.Lock()
ignored_users_persist_lock = threading.Lock()

# dict:
# "123" -> {"filter_id": "123", "added_at": 1234567890.0, ...}
watched_abuse_filters = {}
abuse_filters_lock = threading.Lock()

# maior ID de ocorrência do AbuseLog já percorrida
abuse_filter_state = {"last_log_id": 0}
abuse_state_lock = threading.Lock()

# Contas acionadas por filtros vigiados entram em observação de teste pelas
# cinco próximas edições. Casos e revisões são persistidos para detectar uma
# reversão mesmo depois de reinicializações.
ABUSE_FILTER_TEST_EDIT_LIMIT = 5
ABUSE_FILTER_TEST_CASE_RETENTION_SECONDS = 30 * 24 * 60 * 60
abuse_filter_test_cases = {}
abuse_filter_test_by_user = {}
abuse_filter_test_lock = threading.RLock()
abuse_filter_test_persist_lock = threading.Lock()

# Anti-flood: uma publicação por combinação filtro + usuário a cada 5 min.
# Ocorrências suprimidas não renovam o cooldown.
abuse_filter_user_cooldowns = {}
abuse_filter_user_cooldowns_lock = threading.Lock()

# revisão -> metadados da mensagem do Telegram
posted_edits = {}
posted_edits_lock = threading.Lock()
posted_edits_persist_lock = threading.Lock()

# Estatísticas dos alertas do detector normal.
# Mantidas separadamente das mensagens acompanhadas por 48h (ou 7 dias para
# os alertas aprovados na lista de alto risco).
detection_stats = {
    "records": [],
    "last_report_date": None,
}
detection_stats_lock = threading.Lock()
detection_stats_persist_lock = threading.Lock()

# Estado do último resumo periódico de pendências.
pending_summary_state = {
    "last_sent_at": 0.0,
    "last_signature": "",
}
pending_summary_lock = threading.Lock()
pending_summary_persist_lock = threading.Lock()

# Botões de reversão ("desfazer/refazer") exibidos nas mensagens de
# confirmação das ações administrativas.
reversible_actions = {}
reversible_actions_lock = threading.Lock()
reversible_actions_persist_lock = threading.Lock()
REVERSIBLE_ACTION_TTL_SECONDS = 48 * 60 * 60


# Histórico de ações de manutenção usadas nos relatórios comunitários.
# Eventos são coletados independentemente da escrita na Wikipédia.
community_stats = {
    "events": [],
    "last_preview_date": None,
}
community_stats_lock = threading.Lock()
community_stats_persist_lock = threading.Lock()
COMMUNITY_STATS_RETENTION_DAYS = 400

# Casos marcados manualmente como falsos positivos.
# Ficam fora das estatísticas do detector/canal e permanecem nesta fila
# até que um administrador confirme que o ajuste correspondente no bot
# foi concluído.
false_positives = {}
false_negatives = {}
false_negatives_lock = threading.Lock()
false_negatives_persist_lock = threading.Lock()
false_positives_lock = threading.Lock()
false_positives_persist_lock = threading.Lock()
FALSE_POSITIVE_PAGE_SIZE = 10

user_cache = {}

analysis_queue = queue.Queue()
block_queue = queue.Queue()
protection_queue = queue.Queue()
page_deletion_queue = queue.Queue()

# Controle de flooding dos alertas de bloqueio.
block_rate_lock = threading.Lock()
block_rate_state = {
    "minute_bucket": None,
    "count": 0,
    "summary_sent": False,
}

# Controle de flooding dos alertas de proteção de páginas.
protection_rate_lock = threading.Lock()
protection_rate_state = {
    "minute_bucket": None,
    "count": 0,
    "summary_sent": False,
}

telegram_queue = queue.Queue()

stream_lock = threading.Lock()
stream_connected = False
last_stream_event_at = None
last_ptwiki_edit_at = None
current_stream_response = None

patrol_visibility_supported = None
patrol_visibility_warning_printed = False

# Sessão autenticada para leituras que exigem direitos Wikimedia.
wikimedia_session = requests.Session()
wikimedia_session.headers.update(HEADERS)
wikimedia_auth_lock = threading.Lock()
wikimedia_authenticated = False
wikimedia_authenticated_user = None
wikimedia_auth_error = None
wikimedia_rights = set()
wikimedia_groups = set()

# Diagnóstico do acesso de patrulhamento.
patrol_api_test_ok = None
patrol_api_test_code = None
patrol_api_test_info = None

# Controle explícito do teto de patrulhamento.
patrol_request_lock = threading.Lock()
last_patrol_request_at = 0.0


# =========================================================
# UTILIDADES DE ARQUIVO
# =========================================================

_storage_locks = tuple(threading.RLock() for _ in range(64))


def _storage_lock(path):
    return _storage_locks[hash(os.path.abspath(path)) % len(_storage_locks)]


def _validate_state(path, value, template):
    if isinstance(template, (dict, list)) and not isinstance(value, type(template)):
        raise ValueError(f"Formato inválido em {path}")
    schemas = {
        COMMUNITY_STATS_FILE: ("events", list),
        WIKI_WRITE_CONTROL_FILE: ("paused", bool),
        HIGH_RISK_WRITE_CONTROL_FILE: ("paused", bool),
        FALSE_POSITIVES_FILE: ("items", list),
        FALSE_NEGATIVES_FILE: ("items", list),
        DETECTION_STATS_FILE: ("records", list),
        WIKI_WRITE_QUEUE_FILE: ("pending", list),
    }
    if path in schemas:
        key, kind = schemas[path]
        if not isinstance(value, dict) or not isinstance(value.get(key), kind):
            raise ValueError(f"Campo inválido em {path}: {key}")


def _sync_directory(directory):
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _replace_json(path, data):
    directory = os.path.dirname(path) or "."
    os.makedirs(directory, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=directory)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.flush()
            os.fsync(out.fileno())
        os.replace(tmp, path)
        _sync_directory(directory)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def _read_state(path, template):
    with open(path, encoding="utf-8") as src:
        value = json.load(src)
    _validate_state(path, value, template)
    return value


def atomic_write_json(path, data):
    path = os.fspath(path)
    with _storage_lock(path):
        _validate_state(path, data, data)
        try:
            previous = _read_state(path, data)
        except FileNotFoundError:
            pass
        except ValueError:
            # posted_edits já tem seu próprio mecanismo de restauração.
            if path not in (POSTED_EDITS_FILE, POSTED_EDITS_BACKUP_FILE):
                raise
            if path == POSTED_EDITS_FILE:
                _read_state(POSTED_EDITS_BACKUP_FILE, [])
            os.link(path, path + ".invalid-" + secrets.token_hex(8))
        else:
            if path not in (POSTED_EDITS_FILE, POSTED_EDITS_BACKUP_FILE):
                _replace_json(path + ".bak", previous)
        _replace_json(path, data)


def load_json(path, default):
    path = os.fspath(path)
    with _storage_lock(path):
        try:
            return _read_state(path, default)
        except FileNotFoundError:
            return default
        except (ValueError, OSError) as exc:
            safe_log(f"Estado ilegível em {path}. Verifique o backup antes de restaurar: {exc}")
            raise


def ensure_storage():
    files = [
        WATCHLIST_FILE,
        OBSERVED_USERS_FILE,
        POST_BLOCK_OBSERVATIONS_FILE,
        TEMP_WATCHLIST_FILE,
        IGNORED_USERS_FILE,
        BOT_VERSION_FILE,
        ABUSE_FILTERS_FILE,
        ABUSE_FILTER_STATE_FILE,
        ABUSE_FILTER_TEST_OBSERVATIONS_FILE,
        POSTED_EDITS_FILE,
        DETECTION_STATS_FILE,
        PENDING_SUMMARY_STATE_FILE,
        REVERSIBLE_ACTIONS_FILE,
        COMMUNITY_STATS_FILE,
        FALSE_POSITIVES_FILE,
        FALSE_NEGATIVES_FILE,
        WIKI_REPORT_PREVIEW_FILE,
        WIKI_WRITE_QUEUE_FILE,
        WIKI_WRITE_CONTROL_FILE,
        HIGH_RISK_ARCHIVE_FILE,
        HIGH_RISK_CANDIDATES_FILE,
        HIGH_RISK_WRITE_CONTROL_FILE,
    ]

    directories = {
        os.path.dirname(path)
        for path in files
        if os.path.dirname(path)
    }

    try:
        for directory in directories:
            os.makedirs(directory, exist_ok=True)

            test_file = os.path.join(
                directory,
                ".bot_write_test"
            )

            with open(test_file, "w", encoding="utf-8") as file:
                file.write("ok")
                file.flush()
                os.fsync(file.fileno())

            os.remove(test_file)

        print("✅ Armazenamento gravável.")
        print("📁 Watchlist:", WATCHLIST_FILE)
        print("📁 Contas observadas:", OBSERVED_USERS_FILE)
        print("📁 Observações pós-bloqueio:", POST_BLOCK_OBSERVATIONS_FILE)
        print("📁 Vigilância temporária:", TEMP_WATCHLIST_FILE)
        print("📁 Contas ignoradas:", IGNORED_USERS_FILE)
        print("📁 Filtros de abuso:", ABUSE_FILTERS_FILE)
        print("📁 Estado dos filtros:", ABUSE_FILTER_STATE_FILE)
        print("📁 Edições publicadas:", POSTED_EDITS_FILE)
        print("📁 Estatísticas do detector:", DETECTION_STATS_FILE)
        print("📁 Resumo de pendências:", PENDING_SUMMARY_STATE_FILE)
        print("📁 Ações reversíveis:", REVERSIBLE_ACTIONS_FILE)
        print("📁 Estatísticas comunitárias:", COMMUNITY_STATS_FILE)
        print("📁 Falsos positivos:", FALSE_POSITIVES_FILE)
        print("📁 Prévia de relatório wiki:", WIKI_REPORT_PREVIEW_FILE)
        print("📁 Fila de alto risco da ptwiki:", HIGH_RISK_CANDIDATES_FILE)
        print("📁 Versão do bot:", BOT_VERSION_FILE)

        return True

    except Exception as e:
        print("❌ Erro no armazenamento:", safe_exception(e))
        return False


# =========================================================
# UTILIDADES GERAIS
# =========================================================

def format_age(timestamp):
    if timestamp is None:
        return "nunca"

    seconds = int(max(0, time.time() - timestamp))

    if seconds < 60:
        return f"há {seconds}s"

    minutes = seconds // 60

    if minutes < 60:
        return f"há {minutes} min"

    hours = minutes // 60

    if hours < 24:
        return f"há {hours}h {minutes % 60}min"

    return f"há {hours // 24} dias"


def format_remaining(seconds):
    seconds = max(0, int(seconds))
    minutes = seconds // 60
    hours = minutes // 60

    if hours:
        return f"{hours}h {minutes % 60}min"

    return f"{minutes}min"


def parse_mw_timestamp(value):
    if not value:
        return None

    try:
        return datetime.fromisoformat(
            str(value).replace("Z", "+00:00")
        ).timestamp()
    except Exception:
        return None


def is_ip_address(username):
    if not username:
        return False

    try:
        ipaddress.ip_address(username)
        return True
    except ValueError:
        return False


def username_key(username):
    return (
        username
        .replace("_", " ")
        .strip()
        .casefold()
    )


def is_target_channel(chat):
    if not chat:
        return False

    chat_id = chat.get("id")
    username = chat.get("username", "")

    if TELEGRAM_CHANNEL.startswith("@"):
        return (
            username.lower()
            ==
            TELEGRAM_CHANNEL[1:].lower()
        )

    return str(chat_id) == str(TELEGRAM_CHANNEL)


def safe_log_text(value, max_length=1200):
    """Sanitiza texto antes de gravá-lo em logs.

    Remove credenciais conhecidas, caracteres de controle que poderiam
    falsificar/quebrar linhas de log e limita o tamanho para evitar que
    respostas externas causem flooding nos logs.
    """
    text = str(value)

    secrets = [
        TELEGRAM_TOKEN,
        WIKIMEDIA_BOT_PASSWORD,
        OAUTH_CLIENT_SECRET,
    ]

    for secret in secrets:
        if secret:
            text = text.replace(str(secret), "***REDACTED***")

    if TELEGRAM_TOKEN:
        text = text.replace(
            f"/bot{TELEGRAM_TOKEN}/",
            "/bot***REDACTED***/",
        )

    # Preserva tabulação e espaço, mas neutraliza CR/LF e outros controles.
    text = "".join(
        ch if (ch == "\t" or ord(ch) >= 32) else " "
        for ch in text
    )

    if len(text) > max_length:
        text = text[:max_length] + "…[truncado]"

    return text


def safe_log(message):
    print(safe_log_text(message), flush=True)


def safe_exception(error):
    """Retorna exceção apropriada para log sem expor credenciais."""
    return safe_log_text(repr(error))


# =========================================================
# TELEGRAM
# =========================================================

def remove_telegram_webhook():
    try:
        response = requests.post(
            f"{TELEGRAM_API}/deleteWebhook",
            json={"drop_pending_updates": False},
            timeout=20
        )
        response.raise_for_status()

        if response.json().get("ok"):
            print("✅ Webhook Telegram removido/desativado.")

    except Exception as e:
        print("⚠️ Erro ao remover webhook Telegram:", safe_exception(e))


def check_telegram_webhook():
    try:
        response = requests.get(
            f"{TELEGRAM_API}/getWebhookInfo",
            timeout=20
        )
        response.raise_for_status()

        webhook = (
            response.json()
            .get("result", {})
            .get("url")
        )

        if webhook:
            print("⚠️ Webhook ainda configurado.")
        else:
            print("✅ Webhook atual: nenhum")

    except Exception as e:
        print("⚠️ Erro ao verificar webhook:", safe_exception(e))


def send_telegram_message(text, chat_id=None, parse_mode=None, reply_markup=None, reply_to_message_id=None):
    """
    Retorna o objeto Message do Telegram quando o envio é confirmado.
    Retorna None em erro permanente.
    """

    if chat_id is None:
        chat_id = TELEGRAM_CHANNEL

    while True:
        try:
            payload = {
                "chat_id": chat_id,
                "text": text,
                "disable_web_page_preview": True,
            }

            if parse_mode:
                payload["parse_mode"] = parse_mode

            if reply_markup:
                payload["reply_markup"] = reply_markup

            if reply_to_message_id:
                payload["reply_parameters"] = {
                    "message_id": int(reply_to_message_id),
                    "allow_sending_without_reply": True,
                }

            response = requests.post(
                f"{TELEGRAM_API}/sendMessage",
                json=payload,
                timeout=30
            )

            if response.status_code == 429:
                try:
                    retry_after = (
                        response.json()
                        .get("parameters", {})
                        .get("retry_after", 2)
                    )
                except Exception:
                    retry_after = 2

                time.sleep(retry_after)
                continue

            if response.status_code in (400, 401, 403):
                print(
                    "❌ Telegram rejeitou mensagem:",
                    response.status_code,
                    safe_log_text(response.text)
                )
                return None

            if response.status_code >= 500:
                time.sleep(5)
                continue

            response.raise_for_status()

            data = response.json()

            if not data.get("ok"):
                print("❌ Telegram retornou erro:", safe_log_text(data))
                return None

            return data.get("result")

        except requests.RequestException as e:
            print("⚠️ Erro de rede Telegram:", safe_exception(e))
            time.sleep(5)


def edit_telegram_message(message_id, text, parse_mode=None, reply_markup=None):
    # Retorno False permite persistir uma tentativa de recuperação em vez de travar o monitor.
    for attempt in range(4):
        try:
            payload = {
                "chat_id": TELEGRAM_CHANNEL,
                "message_id": int(message_id),
                "text": text,
                "disable_web_page_preview": True,
            }

            if parse_mode:
                payload["parse_mode"] = parse_mode

            # Reenvia explicitamente o teclado inline ao editar a mensagem.
            # Isso garante que o botão "Observar conta" continue disponível
            # após a mensagem ser marcada como patrulhada ou revertida.
            if reply_markup:
                payload["reply_markup"] = reply_markup

            response = requests.post(
                f"{TELEGRAM_API}/editMessageText",
                json=payload,
                timeout=30
            )

            if response.status_code == 429:
                try:
                    retry_after = (
                        response.json()
                        .get("parameters", {})
                        .get("retry_after", 2)
                    )
                except Exception:
                    retry_after = 2

                time.sleep(min(max(float(retry_after), 1.0), 10.0))
                continue

            # "message is not modified" não é falha relevante.
            if (
                response.status_code == 400
                and
                "message is not modified" in response.text.lower()
            ):
                return True

            if response.status_code in (400, 401, 403):
                print(
                    "⚠️ Telegram não permitiu editar mensagem:",
                    message_id,
                    response.status_code,
                    safe_log_text(response.text)
                )
                return False

            if response.status_code >= 500:
                time.sleep(2)
                continue

            response.raise_for_status()
            return bool(response.json().get("ok"))

        except requests.RequestException as e:
            print("⚠️ Erro ao editar mensagem Telegram:", safe_exception(e))
            time.sleep(2)

    print("⚠️ Telegram: limite de tentativas ao editar mensagem:", message_id)
    return False


def edit_telegram_message_in_chat(chat_id, message_id, text, parse_mode=None, reply_markup=None):
    try:
        payload = {
            "chat_id": chat_id,
            "message_id": int(message_id),
            "text": text,
            "disable_web_page_preview": True,
        }
        if parse_mode:
            payload["parse_mode"] = parse_mode
        if reply_markup is not None:
            payload["reply_markup"] = reply_markup

        response = requests.post(
            f"{TELEGRAM_API}/editMessageText",
            json=payload,
            timeout=30,
        )
        if response.status_code == 400 and "message is not modified" in response.text.lower():
            return True
        response.raise_for_status()
        data = response.json()
        return bool(data.get("ok"))
    except Exception as e:
        print("⚠️ Erro ao paginar pendentes:", safe_exception(e))
        return False


def edit_telegram_reply_markup(message_id, reply_markup):
    """Atualiza apenas os botões, com uma tentativa curta e sem reenviar texto."""
    try:
        response = requests.post(
            f"{TELEGRAM_API}/editMessageReplyMarkup",
            json={
                "chat_id": TELEGRAM_CHANNEL,
                "message_id": int(message_id),
                "reply_markup": reply_markup or {"inline_keyboard": []},
            },
            timeout=20,
        )
        if (
            response.status_code == 400
            and "message is not modified" in response.text.lower()
        ):
            return True
        response.raise_for_status()
        return bool(response.json().get("ok"))
    except Exception as exc:
        print("⚠️ Erro ao atualizar botões Telegram:", safe_exception(exc))
        return False



# =========================================================
# ESTATÍSTICAS COMUNITÁRIAS E RELATÓRIOS WIKI
# =========================================================

def save_community_stats():
    with community_stats_persist_lock:
        with community_stats_lock:
            data = {
                "events": list(community_stats.get("events", [])),
                "last_preview_date": community_stats.get("last_preview_date"),
            }
        atomic_write_json(COMMUNITY_STATS_FILE, data)


def cleanup_community_stats(save=True):
    cutoff = time.time() - COMMUNITY_STATS_RETENTION_DAYS * 86400
    changed = False

    with community_stats_lock:
        old = community_stats.get("events", [])
        kept = []
        for item in old:
            try:
                ts = float(item.get("timestamp", 0))
            except Exception:
                continue
            if ts >= cutoff:
                kept.append(item)

        if len(kept) != len(old):
            community_stats["events"] = kept
            changed = True

    if changed and save:
        try:
            save_community_stats()
        except Exception as e:
            print("⚠️ Erro ao limpar estatísticas comunitárias:", safe_exception(e))


def save_false_positives():
    with false_positives_persist_lock:
        with false_positives_lock:
            data = {
                "items": list(false_positives.values())
            }
        atomic_write_json(FALSE_POSITIVES_FILE, data)


def load_false_positives():
    global false_positives

    data = load_json(FALSE_POSITIVES_FILE, {"items": []})
    loaded = {}

    items = data.get("items", []) if isinstance(data, dict) else []
    for item in items:
        if not isinstance(item, dict):
            continue
        try:
            revision_id = int(item.get("revision_id"))
        except Exception:
            continue

        normalized = dict(item)
        normalized["revision_id"] = revision_id
        loaded[str(revision_id)] = normalized

    with false_positives_lock:
        false_positives = loaded

    print(
        "✅ Falsos positivos carregados:",
        len(loaded),
        "| pendentes de ajuste:",
        sum(1 for item in loaded.values() if not item.get("resolved_at"))
    )


def save_false_negatives():
    with false_negatives_persist_lock:
        with false_negatives_lock:
            data = {"items": list(false_negatives.values())}
        atomic_write_json(FALSE_NEGATIVES_FILE, data)


def load_false_negatives():
    global false_negatives
    data = load_json(FALSE_NEGATIVES_FILE, {"items": []})
    loaded = {}
    for item in data.get("items", []) if isinstance(data, dict) else []:
        if not isinstance(item, dict):
            continue
        try:
            rid = int(item.get("revision_id"))
        except Exception:
            continue
        item = dict(item)
        item["revision_id"] = rid
        loaded[str(rid)] = item
    with false_negatives_lock:
        false_negatives = loaded
    print("✅ Falsos negativos carregados:", len(loaded), "| aguardando ajuste:", sum(1 for x in loaded.values() if not x.get("resolved_at")))


def normalize_similarity_name(value):
    value = unicodedata.normalize("NFKD", str(value or ""))
    value = "".join(ch for ch in value if not unicodedata.combining(ch))
    return re.sub(r"[^a-z0-9]+", "", value.casefold())


def strong_title_creator_similarity(title, username):
    a = normalize_similarity_name(str(title or "").split(":", 1)[-1])
    b = normalize_similarity_name(username)
    if min(len(a), len(b)) < 5:
        return False, 0.0
    ratio = difflib.SequenceMatcher(None, a, b).ratio()
    containment = min(len(a), len(b)) / max(len(a), len(b)) if (a in b or b in a) else 0.0
    similarity = max(ratio, containment)
    return similarity >= 0.86, similarity


def new_page_promotional_signals(change, diff):
    if change.get("type") != "new":
        return {"bonus": 0.0, "signals": []}
    added = str(diff.get("added", "") or "").casefold()
    if not added:
        return {"bonus": 0.0, "signals": []}
    signals, bonus = [], 0.0
    has_ref = any(x in added for x in ("<ref", "{{citar ", "{{cite ", "== referências ==", "== referencias =="))
    if not has_ref and len(added) >= 180:
        signals.append("página nova sem referências aparentes")
        bonus += 0.05
    terms = ("empresa", "agência", "agencia", "marketing", "marca", "serviços", "servicos", "clientes", "fundada", "fundado", "sede", "startup", "negócio", "negocio", "empreendimento", "loja", "consultoria", "grupo empresarial")
    hits = sum(1 for term in terms if term in added)
    if hits >= 2:
        signals.append("múltiplos sinais de texto institucional/promocional")
        bonus += min(0.10, 0.04 + 0.02 * hits)
    close, similarity = strong_title_creator_similarity(change.get("title"), change.get("user"))
    if close:
        signals.append(f"forte semelhança título↔criador ({similarity:.0%})")
        bonus += 0.08
    # Um único indício nunca recebe bônus forte. O ganho relevante exige combinação contextual.
    if len(signals) < 2:
        bonus = min(bonus, 0.04)
    return {"bonus": min(0.20, bonus), "signals": signals}


def fetch_revision_for_calibration(revision_id):
    response = requests.get(WIKIPEDIA_API, params={"action":"query","format":"json","formatversion":2,"prop":"revisions","revids":int(revision_id),"rvprop":"ids|timestamp|user|comment|content","rvslots":"main"}, headers=HEADERS, timeout=30)
    response.raise_for_status()
    pages = response.json().get("query", {}).get("pages", [])
    if not pages or pages[0].get("missing"):
        raise ValueError("revisão não encontrada")
    page=pages[0]; revs=page.get("revisions", [])
    if not revs: raise ValueError("revisão não encontrada")
    rev=revs[0]
    response = requests.get(WIKIPEDIA_API, params={"action":"query","format":"json","formatversion":2,"prop":"revisions","pageids":page.get("pageid"),"rvdir":"newer","rvlimit":1,"rvprop":"ids"}, headers=HEADERS, timeout=30)
    response.raise_for_status()
    fp=response.json().get("query",{}).get("pages",[])
    fr=(fp[0].get("revisions",[]) if fp else [])
    is_new=bool(fr and int(fr[0].get("revid") or 0)==int(revision_id))
    content=((rev.get("slots") or {}).get("main") or {}).get("content", "") or ""
    return page, rev, is_new, {"added":content[:MAX_DIFF_CHARS], "removed":""}


def register_false_negative(revision_id, actor):
    rid=int(revision_id)
    page, rev, is_new, diff = fetch_revision_for_calibration(rid)
    rr=get_revert_risk(rid)
    change={"type":"new" if is_new else "edit", "title":page.get("title") or "", "user":rev.get("user") or ""}
    promo=new_page_promotional_signals(change,diff)
    item={"revision_id":rid,"title":change["title"],"username":change["user"],"edit_comment":rev.get("comment") or "","revision_timestamp":rev.get("timestamp"),"is_new_page":is_new,"revert_risk":rr,"promotional_bonus":promo["bonus"],"promotional_signals":promo["signals"],"reported_at":time.time(),"reported_by":actor,"resolved_at":None,"resolved_by":None}
    with false_negatives_lock:
        false_negatives[str(rid)]=item
    save_false_negatives()
    return item


def false_negative_metrics():
    with false_negatives_lock:
        items=list(false_negatives.values())
    return {"total":len(items),"resolved":sum(bool(x.get("resolved_at")) for x in items),"unresolved":sum(not x.get("resolved_at") for x in items)}


def telegram_actor_mention(record):
    """Return an HTML mention for the original false-positive reporter when possible."""
    username = str(record.get("marked_by_username") or "").strip().lstrip("@")
    user_id = record.get("marked_by_user_id")
    label = html.escape(str(record.get("marked_by") or "administrador"))
    if user_id:
        try:
            return f'<a href="tg://user?id={int(user_id)}">{label}</a>'
        except (ValueError, TypeError):
            pass
    if username and all(c.isalnum() or c == "_" for c in username):
        return f'<a href="https://t.me/{html.escape(username)}">@{html.escape(username)}</a>'
    return label


def unresolved_false_positives():
    with false_positives_lock:
        items = [
            dict(item)
            for item in false_positives.values()
            if not item.get("resolved_at")
        ]

    def safe_marked_at(item):
        try:
            return float(item.get("marked_at") or 0)
        except (TypeError, ValueError):
            return 0.0

    items.sort(key=safe_marked_at)
    return items


def false_positive_revision_ids():
    with false_positives_lock:
        return {
            int(item.get("revision_id"))
            for item in false_positives.values()
            if item.get("revision_id") is not None
        }


def register_false_positive(record, actor, reporter_user_id=None, reporter_username=None):
    revision_id = int(record["revision_id"])
    now = time.time()

    item = {
        "revision_id": revision_id,
        "title": record.get("title"),
        "username": record.get("username"),
        "edit_comment": record.get("edit_comment"),
        "diff_url": record.get("diff_url"),
        "revert_risk": record.get("revert_risk"),
        "cope_b": record.get("cope_b"),
        "prior_history": record.get("prior_history"),
        "final_score": record.get("final_score"),
        "telegram_message_id": record.get("message_id"),
        "alert_kind": record.get("alert_kind"),
        "posted_at": record.get("posted_at"),
        "marked_at": now,
        "marked_by": actor,
        "marked_by_user_id": reporter_user_id,
        "marked_by_username": reporter_username,
        "resolved_at": None,
        "resolved_by": None,
    }

    with false_positives_lock:
        false_positives[str(revision_id)] = item

    save_false_positives()
    return item


def mark_false_positive_fixed(revision_id, actor):
    key = str(int(revision_id))
    now = time.time()

    with false_positives_lock:
        item = false_positives.get(key)
        if not item:
            return None, "not_found"
        if item.get("resolved_at"):
            return dict(item), "already_resolved"

        item["resolved_at"] = now
        item["resolved_by"] = actor
        result = dict(item)

    save_false_positives()
    return result, "resolved"


def telegram_assessment_html(revert_risk, cope_b, risk_text="", prior_history=None):
    lines = [risk_text] if risk_text else []
    if revert_risk is not None:
        try:
            percentage = round(float(revert_risk) * 100)
            lines.append(f"📊 <b>Risco de reversão:</b> {percentage}%")
        except (TypeError, ValueError, OverflowError):
            pass

    if isinstance(cope_b, dict) and cope_b.get("label") in ("0", "1"):
        classification = (
            "⚠️ Vandalismo identificado"
            if cope_b["label"] == "1"
            else "🆗 Vandalismo <b>não</b> identificado"
        )
        lines.append(f"🔎 <b>Triagem pela IA:</b> {classification}")
        try:
            confidence = round(float(cope_b.get("confidence")) * 100)
            lines.append(f"<b>Confiança na triagem:</b> {confidence}%")
        except (TypeError, ValueError, OverflowError):
            pass

    if prior_history in ("Sim", "Não", "Indisponível"):
        lines.append(f"📋 <b>Bloqueio ou aviso prévio?</b> {prior_history}")
    return "\n".join(lines)


def false_positive_message(item, fixed=False):
    title = article_link_html(item.get("title") or "Sem título")
    username = user_contributions_link_html(
        item.get("username") or "Desconhecido"
    )
    comment = html.escape(
        str(item.get("edit_comment") or "Sem resumo")
    )
    diff_url = item.get("diff_url") or ""
    edit_link = edit_link_html(diff_url)

    assessment = telegram_assessment_html(
        item.get("revert_risk"), item.get("cope_b"),
        prior_history=item.get("prior_history"),
    )
    risk_line = f"\n{assessment}\n" if assessment else ""

    if fixed:
        actor = html.escape(
            str(item.get("resolved_by") or "administrador do canal")
        )
        return (
            "✅ Falso positivo revisado\n\n"
            f"📝 {title}\n"
            f"👤 {username}\n"
            f"💬 {comment}\n"
            f"{risk_line}\n"
            f"{edit_link}\n"
            f"🛠 Concluído por: {actor}"
        )

    actor = html.escape(
        str(item.get("marked_by") or "administrador do canal")
    )
    return (
        "⚠️ Possível edição incorreta marcada como falso positivo\n"
        "Edição encaminhada para verificação.\n\n"
        f"📝 {title}\n"
        f"👤 {username}\n"
        f"💬 {comment}\n"
        f"{risk_line}\n"
        f"{edit_link}\n"
        f"🏷 Marcado por: {actor}"
    )


def false_positive_management_metrics(start_ts, end_ts):
    with false_positives_lock:
        items = [dict(item) for item in false_positives.values()]

    def ts(item, field):
        try:
            return float(item.get(field) or 0)
        except (TypeError, ValueError):
            return 0.0

    reported = [
        item for item in items
        if start_ts <= ts(item, "marked_at") < end_ts
    ]
    adjusted = [
        item for item in items
        if ts(item, "resolved_at") > 0
        and start_ts <= ts(item, "resolved_at") < end_ts
    ]
    backlog_at_end = [
        item for item in items
        if ts(item, "marked_at") < end_ts
        and (
            ts(item, "resolved_at") == 0
            or ts(item, "resolved_at") >= end_ts
        )
    ]
    closed_from_reported = [
        item for item in reported
        if 0 < ts(item, "resolved_at") < end_ts
    ]
    close_rate = (
        len(closed_from_reported) / len(reported) * 100
        if reported else 0.0
    )

    adjustment_times = []
    for item in adjusted:
        marked_at = ts(item, "marked_at")
        resolved_at = ts(item, "resolved_at")
        if marked_at and resolved_at >= marked_at:
            adjustment_times.append(resolved_at - marked_at)

    reporter_counts = Counter(
        str(item.get("marked_by") or "administrador não identificado")
        for item in reported
    )

    return {
        "reported": len(reported),
        "adjusted": len(adjusted),
        "backlog": len(backlog_at_end),
        "close_rate": close_rate,
        "median_adjustment_seconds": median(adjustment_times) if adjustment_times else None,
        "reporter_counts": reporter_counts,
    }

def wikitext_false_positive_reporters(counter, top=5):
    rows = counter.most_common(top)
    if not rows:
        return "''Nenhum falso positivo foi reportado no período.''"

    lines = [
        '{| class="wikitable sortable"',
        "! Posição !! Editor/administrador !! Falsos positivos reportados",
    ]
    medals = ["🥇", "🥈", "🥉"]

    for index, (actor, count) in enumerate(rows, start=1):
        medal = medals[index - 1] if index <= 3 else str(index)
        lines.extend([
            "|-",
            f"| {medal} || {actor} || {count}",
        ])

    lines.append("|}")
    return "\n".join(lines)


def false_positive_list_message(page=0):
    items = unresolved_false_positives()
    total = len(items)

    now = time.time()
    tz = ZoneInfo(REPORT_TIMEZONE)
    now_dt = datetime.fromtimestamp(now, tz)
    month_start = now_dt.replace(
        day=1, hour=0, minute=0, second=0, microsecond=0
    )
    metrics = false_positive_management_metrics(
        month_start.timestamp(),
        now,
    )

    summary = (
        "📊 <b>Gestão no mês atual</b>\n"
        f"🏷 Reportados: {metrics['reported']}\n"
        f"🛠 Ajustados: {metrics['adjusted']}\n"
        f"📥 Backlog atual: {total}\n\n"
    )

    if total == 0:
        return (
            "🏷 <b>Falsos positivos pendentes de ajuste</b>\n\n"
            + summary
            + "✅ Nenhum falso positivo aguardando correção no bot."
        )

    pages = max(1, math.ceil(total / FALSE_POSITIVE_PAGE_SIZE))
    page = max(0, min(int(page), pages - 1))
    start = page * FALSE_POSITIVE_PAGE_SIZE
    visible = items[start:start + FALSE_POSITIVE_PAGE_SIZE]

    blocks = []
    for number, item in enumerate(visible, start=start + 1):
        revision_id = int(item["revision_id"])
        title = html.escape(str(item.get("title") or "Sem título"))
        username = html.escape(str(item.get("username") or "Desconhecido"))
        marked_by = html.escape(
            str(item.get("marked_by") or "administrador")
        )
        post_url = telegram_post_url(item.get("telegram_message_id"))
        link = post_url or f"https://pt.wikipedia.org/w/index.php?diff={revision_id}"
        label = "Ver aviso" if post_url else "Ver diff"
        link_line = (
            f'\n🔗 <a href="{html.escape(link, quote=True)}">{label}</a>'
        )

        blocks.append(
            f"{number}. <b>{title}</b> — {username}\n"
            f"🆔 Revisão: <code>{revision_id}</code>\n"
            f"🏷 Marcado por: {marked_by}"
            f"{link_line}\n"
            f"✅ Após ajustar o bot: <code>/resolverfalso {revision_id}</code>"
        )

    return (
        "🏷 <b>Falsos positivos pendentes de ajuste</b>\n\n"
        + summary
        + "\n\n".join(blocks)
        + f"\n\n📄 Página {page + 1}/{pages} · {total} pendentes"
        + (
            "\nUse <code>/falsospositivos N</code> para outra página."
            if pages > 1 else ""
        )
    )


def load_community_stats():
    global community_stats

    if not os.path.isfile(COMMUNITY_STATS_FILE):
        print("⛔ Arquivo de estatísticas comunitárias ausente:", COMMUNITY_STATS_FILE,
              "— não criar arquivo vazio automaticamente; conferir volume persistente.")
        return
    try:
        with open(COMMUNITY_STATS_FILE, "r", encoding="utf-8") as source:
            data = json.load(source)
        if not isinstance(data, dict) or not isinstance(data.get("events"), list):
            raise ValueError("formato inválido: campo events não é lista")
    except (OSError, ValueError, TypeError) as exc:
        print("⛔ Falha ao carregar estatísticas; arquivo original preservado:", safe_exception(exc))
        return

    loaded = []
    if isinstance(data, dict):
        for item in data.get("events", []):
            if not isinstance(item, dict):
                continue
            try:
                item = dict(item)
                item["timestamp"] = float(item.get("timestamp", 0))
            except Exception:
                continue
            loaded.append(item)

    with community_stats_lock:
        community_stats = {
            "events": loaded,
            "last_preview_date": (
                data.get("last_preview_date")
                if isinstance(data, dict)
                else None
            ),
        }

    if data["events"] and not loaded:
        print("⛔ Eventos comunitários inválidos: arquivo original preservado; publicação bloqueada.")
        with community_stats_lock:
            community_stats["events"] = []
        return
    cleanup_community_stats(save=False)
    try:
        save_community_stats()
    except Exception:
        pass

    print("✅ Eventos comunitários carregados:", len(loaded))


def record_community_event(
    kind,
    actor=None,
    title=None,
    timestamp=None,
    revision_id=None,
    latency=None,
    categories=None,
    metadata=None,
):
    event = {
        "kind": str(kind or "").strip(),
        "actor": str(actor).strip() if actor else None,
        "title": str(title).strip() if title else None,
        "timestamp": float(timestamp or time.time()),
        "revision_id": int(revision_id) if revision_id is not None else None,
        "latency": float(latency) if latency is not None else None,
        "categories": [
            str(value)
            for value in (categories or [])
            if value
        ][:30],
        "metadata": dict(metadata or {}),
    }

    # Deduplicação simples para eventos associados a revisão/log.
    dedupe = (
        event["kind"],
        event.get("revision_id"),
        event.get("actor"),
        event.get("title"),
    )

    with community_stats_lock:
        for old in reversed(community_stats.get("events", [])[-500:]):
            old_key = (
                old.get("kind"),
                old.get("revision_id"),
                old.get("actor"),
                old.get("title"),
            )
            if event.get("revision_id") is not None and old_key == dedupe:
                return False

        community_stats.setdefault("events", []).append(event)

    try:
        save_community_stats()
    except Exception as e:
        print("⚠️ Erro ao persistir evento comunitário:", safe_exception(e))
        return False

    return True


def get_page_categories(title):
    """Categorias atuais da página, usadas apenas após caso confirmado."""
    if not title:
        return []

    try:
        response = wikimedia_session.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "prop": "categories",
                "titles": title,
                "cllimit": 50,
                "clshow": "!hidden",
            },
            timeout=18,
        )
        response.raise_for_status()
        pages = response.json().get("query", {}).get("pages", [])
        if not pages:
            return []

        result = []
        for item in pages[0].get("categories", []):
            name = str(item.get("title") or "")
            if name.startswith("Categoria:"):
                name = name[len("Categoria:"):]
            if name:
                result.append(name)
        return result[:30]

    except Exception as e:
        print("⚠️ Não foi possível obter categorias da página:", safe_exception(e))
        return []


def get_patroller_username(title, revision_id):
    """Identifica o patrulhador pelo log de patrol quando disponível."""
    try:
        response = wikimedia_session.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "logevents",
                "letype": "patrol",
                "letitle": title,
                "leprop": "title|user|timestamp|type|details",
                "lelimit": 20,
            },
            timeout=18,
        )
        response.raise_for_status()

        for event in response.json().get("query", {}).get("logevents", []):
            params = event.get("params") or {}
            try:
                current_revision = int(
                    params.get("curid")
                    or params.get("cur_id")
                    or 0
                )
            except Exception:
                current_revision = 0

            auto = params.get("auto")
            if current_revision == int(revision_id) and not auto:
                return event.get("user") or None

    except Exception as e:
        print("⚠️ Não foi possível identificar patrulhador:", safe_exception(e))

    return None


def wiki_writing_paused():
    """Persisted operator override; fail closed if control file is unreadable."""
    try:
        state = load_json(WIKI_WRITE_CONTROL_FILE, {"paused": False})
        if not isinstance(state, dict):
            return True
        return bool(state.get("paused", False))
    except Exception as exc:
        print("⚠️ Não foi possível ler controle da escrita wiki:", safe_exception(exc))
        return True


def set_wiki_writing_paused(paused):
    with WIKI_WRITE_LOCK:
        atomic_write_json(WIKI_WRITE_CONTROL_FILE, {"paused": bool(paused)})


def wiki_write_status_snapshot():
    """Read effective writing state and pending edit count from persistent state."""
    with WIKI_WRITE_LOCK:
        paused = wiki_writing_paused()
        state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": [], "last_attempt": 0})
        pending = state.get("pending", []) if isinstance(state, dict) else []
        return (bool(WIKI_WRITE_ENABLED and not paused), len(pending) if isinstance(pending, list) else 0)


def wiki_title_is_allowed(title):
    return (
        isinstance(title, str)
        and title.startswith(WIKI_ALLOWED_TITLE_PREFIX)
        and len(title) > len(WIKI_ALLOWED_TITLE_PREFIX)
    )


def wiki_high_risk_title_is_allowed(title):
    """Allow only the fixed high-risk pages and ISO-dated daily archives."""
    if title in {
        WIKI_HIGH_RISK_TITLE,
        WIKI_HIGH_RISK_SUMMARY_TITLE,
        WIKI_HIGH_RISK_ARCHIVE_INDEX_TITLE,
        WIKI_HIGH_RISK_HEADER_TITLE,
        WIKI_HIGH_RISK_MANUAL_TITLE,
        WIKI_HIGH_RISK_ENTRY_TEMPLATE_TITLE,
    }:
        return True
    if not isinstance(title, str) or not title.startswith(WIKI_HIGH_RISK_ARCHIVE_PREFIX):
        return False
    suffix = title[len(WIKI_HIGH_RISK_ARCHIVE_PREFIX):]
    try:
        return datetime.strptime(suffix, "%Y-%m-%d").strftime("%Y-%m-%d") == suffix
    except ValueError:
        return False


def get_wikimedia_csrf_token():
    if not wikimedia_authenticated:
        raise RuntimeError("sessão Wikimedia não autenticada")

    response = wikimedia_session.get(
        WIKIPEDIA_API,
        params={
            "action": "query",
            "meta": "tokens",
            "type": "csrf",
            "format": "json",
            "formatversion": 2,
        },
        timeout=25,
    )
    response.raise_for_status()
    data = response.json()
    error = data.get("error") if isinstance(data, dict) else None
    if isinstance(error, dict) and error.get("code") in {"notloggedin", "assertuserfailed", "readapidenied"}:
        if not wikimedia_login():
            raise RuntimeError("Falha ao renovar sessão para token CSRF: " + str(error))
        response = wikimedia_session.get(
            WIKIPEDIA_API,
            params={"action": "query", "meta": "tokens", "type": "csrf", "format": "json", "formatversion": 2, "assert": "user"},
            timeout=25,
        )
        response.raise_for_status()
        data = response.json()
    if data.get("error"):
        raise RuntimeError("Falha ao obter token CSRF: " + str(data["error"]))
    token = data.get("query", {}).get("tokens", {}).get("csrftoken")
    if not token or token == "+\\":
        raise RuntimeError("token CSRF não retornado")
    return token


def wiki_page_exists(title):
    _response, data = wikimedia_api_get({"action":"query","format":"json","formatversion":2,"titles":title})
    if data.get("error"):
        raise RuntimeError("Falha ao consultar existência da página: " + str(data["error"]))
    pages = ((data or {}).get("query") or {}).get("pages") or []
    if not pages:
        raise RuntimeError("Resposta da API sem dados da página; criação bloqueada por segurança")
    return not bool(pages[0].get("missing"))


def wiki_creation_allowed(title):
    return WIKI_CREATE_ENABLED and (
        title in (WIKI_STATUS_TITLE, WIKI_STATISTICS_TITLE, WIKI_ADJUSTMENTS_TITLE, WIKI_PATTERN_TITLE)
        or title in {COPYVIO_TITLE, WIKI_HIGH_RISK_HELP_TITLE, WIKI_HIGH_RISK_PANEL_STATUS_TITLE}
        or wiki_report_creation_allowed(title)
        or wiki_high_risk_title_is_allowed(title)
    )


def wiki_page_write_context(title):
    """Return the base revision and timestamps needed for conflict-safe writes."""
    _response, data = wikimedia_api_get({
        "action": "query", "format": "json", "formatversion": 2,
        "prop": "revisions", "titles": title, "rvlimit": 1,
        "rvprop": "ids|timestamp", "curtimestamp": 1,
    })
    if data.get("error"):
        raise RuntimeError("Falha ao consultar base da página: " + str(data["error"]))
    pages = ((data or {}).get("query") or {}).get("pages") or []
    if not pages:
        raise RuntimeError("Resposta da API sem contexto da página")
    page = pages[0]
    missing = bool(page.get("missing") is True or "missing" in page)
    revisions = page.get("revisions") or []
    revision = revisions[0] if revisions else {}
    return {
        "exists": not missing,
        "revid": int(revision.get("revid") or 0),
        "timestamp": revision.get("timestamp"),
        "starttimestamp": data.get("curtimestamp"),
    }


def wiki_report_creation_allowed(title):
    if not isinstance(title, str):
        return False
    for prefix, pattern in (
        (WIKI_DAILY_REPORT_PREFIX, r"[0-9]{4}-[0-9]{2}-[0-9]{2}"),
        (WIKI_MONTHLY_REPORT_PREFIX, r"[0-9]{4}-[0-9]{2}"),
    ):
        if not title.startswith(prefix):
            continue
        suffix = title[len(prefix):]
        if not re.fullmatch(pattern, suffix):
            return False
        try:
            if prefix == WIKI_DAILY_REPORT_PREFIX:
                return datetime.strptime(suffix, "%Y-%m-%d").strftime("%Y-%m-%d") == suffix
            return datetime.strptime(suffix, "%Y-%m").strftime("%Y-%m") == suffix
        except ValueError:
            return False
    return False


def wiki_pending_pages_snapshot():
    """Persistent inventory independent of the actual publication queue."""
    data = load_json(WIKI_PENDING_PAGES_FILE, {"titles": []})
    titles = data.get("titles", []) if isinstance(data, dict) else []
    return sorted({title for title in titles if isinstance(title, str) and wiki_title_is_allowed(title)})


def mark_wiki_page_pending(title):
    if not wiki_title_is_allowed(title):
        raise PermissionError("Título wiki não autorizado")
    with WIKI_WRITE_LOCK:
        titles = set(wiki_pending_pages_snapshot())
        titles.add(title)
        atomic_write_json(WIKI_PENDING_PAGES_FILE, {"titles": sorted(titles)})


def mark_wiki_page_published(title):
    with WIKI_WRITE_LOCK:
        titles = set(wiki_pending_pages_snapshot())
        titles.discard(title)
        atomic_write_json(WIKI_PENDING_PAGES_FILE, {"titles": sorted(titles)})


def wiki_statistics_publication_safe(wikitext):
    """Fail closed: never replace a populated wiki report with empty local data."""
    if not isinstance(wikitext, str) or not wikitext.strip():
        return False
    with community_stats_lock:
        events_count = len(community_stats.get("events", []))
    if events_count == 0:
        print("⛔ Estatísticas wiki bloqueadas: nenhum evento comunitário carregado; verificar volume /data e COMMUNITY_STATS_FILE.")
        return False
    # Also reject a stale zeroed payload already persisted in the write queue.
    if "* Reversões identificadas: 0" in wikitext and "* Patrulhamentos identificados: 0" in wikitext and "* Eliminações identificadas: 0" in wikitext and "Sem alertas suficientes para as distribuições." in wikitext:
        print("⛔ Estatísticas wiki bloqueadas: relatório zerado/incompleto.")
        return False
    return True


def queue_wiki_edit(
    title,
    wikitext,
    summary,
    *,
    write_class="general",
    priority=False,
    publication_revision_ids=None,
):
    """Coalesce pending writes by title; no network access here."""
    if not wiki_title_is_allowed(title):
        raise PermissionError("Título fora das subpáginas autorizadas")
    if not isinstance(wikitext, str) or not wikitext.strip():
        raise ValueError("Conteúdo wiki vazio")
    if title == WIKI_STATISTICS_TITLE and not wiki_statistics_publication_safe(wikitext):
        return False
    if write_class not in {"general", "high_risk"}:
        raise ValueError("Classe de escrita wiki inválida")
    if write_class == "high_risk" and not wiki_high_risk_title_is_allowed(title):
        raise PermissionError("Título fora da lista de alto risco autorizada")
    digest = hashlib.sha256(wikitext.encode("utf-8")).hexdigest()
    with WIKI_WRITE_LOCK:
        state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": [], "last_attempt": 0})
        if not isinstance(state, dict):
            state = {"pending": [], "last_attempt": 0}
        current = next(
            (item for item in state.get("pending", []) if item.get("title") == title),
            None,
        )
        if (
            isinstance(current, dict)
            and current.get("digest") == digest
            and current.get("write_class", "general") == write_class
        ):
            return False
        if (state.get("published_hashes") or {}).get(title) == digest:
            if title in {WIKI_HIGH_RISK_SUMMARY_TITLE, WIKI_HIGH_RISK_PANEL_STATUS_TITLE} and current:
                state["pending"].remove(current)
                atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
            return False
        mark_wiki_page_pending(title)
        pending = [item for item in state.get("pending", []) if item.get("title") != title]
        item = {
            "title": title,
            "text": wikitext,
            "summary": summary,
            "write_class": write_class,
            "digest": digest,
            "queued_at": (current or {}).get("queued_at") or time.time(),
        }
        if publication_revision_ids:
            item["publication_revision_ids"] = sorted({
                int(value) for value in publication_revision_ids
            })
        if priority:
            pending.insert(0, item)
        else:
            pending.append(item)
        state["pending"] = pending
        atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
    return True


def wiki_spamblacklist_retry_text(wikitext, error):
    """Neutraliza somente termos explicitamente apontados pela API spamblacklist."""
    if not isinstance(error, dict) or error.get("code") != "spamblacklist":
        return None
    matches = error.get("spamblacklist", {}).get("matches") or error.get("matches") or []
    if isinstance(matches, str):
        matches = [matches]
    cleaned = str(wikitext)
    changed = False
    for match in matches:
        term = str(match or "").strip()
        if not term:
            continue
        replacement = term.replace(".", "&#46;")
        if replacement == term:
            replacement = "&#8203;".join(term)
        pattern = re.compile(re.escape(term), re.I)
        cleaned2, count = pattern.subn(replacement, cleaned)
        if count:
            cleaned, changed = cleaned2, True
    return cleaned if changed else None


def wiki_write_interval_seconds(write_class):
    if write_class == "high_risk":
        return WIKI_HIGH_RISK_WRITE_INTERVAL_SECONDS
    return WIKI_WRITE_INTERVAL_SECONDS


def wiki_last_attempt(state, write_class):
    attempts = state.get("last_attempts") if isinstance(state, dict) else None
    if isinstance(attempts, dict) and attempts.get(write_class) is not None:
        return float(attempts.get(write_class) or 0)
    if write_class == "general":
        return float((state or {}).get("last_attempt") or 0)
    return 0.0


def wiki_edit_page(title, wikitext, summary, write_class="general"):
    """Single guarded write entry point, called only by the queue worker."""
    if not WIKI_WRITE_ENABLED or wiki_writing_paused():
        return False
    if not wiki_title_is_allowed(title):
        raise PermissionError("Título wiki não autorizado")
    if write_class == "high_risk" and not wiki_high_risk_title_is_allowed(title):
        raise PermissionError("Título de alto risco não autorizado")
    with WIKI_WRITE_LOCK:
        state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": [], "last_attempt": 0})
        interval = wiki_write_interval_seconds(write_class)
        now = time.time()
        last_any_attempt = float(
            state.get("last_any_attempt") or state.get("last_attempt") or 0
        )
        if (
            wiki_writing_paused()
            or now - wiki_last_attempt(state, write_class) < interval
            or now - last_any_attempt < WIKI_GLOBAL_WRITE_INTERVAL_SECONDS
        ):
            return False
        # Reserve the slot BEFORE any remote operation; crashes cannot cause a burst.
        reserved_at = now
        state["last_any_attempt"] = reserved_at
        state.setdefault("last_attempts", {})[write_class] = reserved_at
        if write_class == "general":
            state["last_attempt"] = reserved_at
        atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
        context = wiki_page_write_context(title)
        day = high_risk_archive_day_from_title(title)
        current_cards_text = None
        if context["exists"] and (title == WIKI_HIGH_RISK_TITLE or day):
            current_cards_text = _revision_content_for_diff(context["revid"], missing=None)
            if current_cards_text is None or not high_risk_card_replacement_is_safe(
                current_cards_text, wikitext, now, day=day,
            ):
                state.setdefault("high_risk_write_retry_at", {})[title] = time.time() + 120
                atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
                print("⚠️ Publicação adiada: a atualização retiraria cards sem justificativa confirmada:", title)
                return False
        if title == WIKI_HIGH_RISK_PANEL_STATUS_TITLE and context.get("timestamp"):
            last_revision = datetime.fromisoformat(context["timestamp"].replace("Z", "+00:00")).timestamp()
            if now - last_revision < WIKI_HIGH_RISK_PANEL_STATUS_INTERVAL:
                state["review_status_last_edit_at"] = last_revision
                atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
                return False
        if title == COPYVIO_TITLE:
            current = _revision_content_for_diff(context["revid"], missing=None) if context["exists"] else ""
            if context["exists"] and current is None:
                # Treat an unreadable base as an error rather than replacing editor content.
                raise RuntimeError("Base da página de suspeitas de cópia indisponível")
            wikitext = copyvio_merge_page(current, wikitext)
        if title == WIKI_HIGH_RISK_HELP_TITLE:
            current = _revision_content_for_diff(context["revid"], missing=None) if context["exists"] else ""
            if current is None:
                raise RuntimeError("Não foi possível ler a versão atual da Ajuda")
            wikitext = merge_high_risk_help_wikitext(current, wikitext)
        exists = context["exists"]
        create = not exists
        if create and not wiki_creation_allowed(title):
            record_status_operation("wiki_blocked", "Criação não autorizada")
            print("📄 Página ausente; criação bloqueada:", title)
            return False
        # A deletion log is a hard stop for any attempt to recreate a page.
        if create and get_latest_deletion_log(title):
            record_status_operation("wiki_blocked", "Página eliminada; recriação automática bloqueada")
            print("⛔ Página eliminada; recriação automática proibida:", title)
            return False
        if not wikimedia_authenticated and not wikimedia_login():
            raise RuntimeError("Falha ao autenticar sessão de escrita Wikimedia")
        token = get_wikimedia_csrf_token()
        payload = {
            "action": "edit", "format": "json", "formatversion": 2,
            "title": title, "text": wikitext, "summary": summary,
            "token": token, "assert": "bot", "assertuser": wikimedia_authenticated_user,
            "bot": 1, "maxlag": 5,
        }
        if context.get("starttimestamp"):
            payload["starttimestamp"] = context["starttimestamp"]
        if exists:
            payload["baserevid"] = context["revid"]
            if context.get("timestamp"):
                payload["basetimestamp"] = context["timestamp"]
        payload["createonly" if create else "nocreate"] = 1
        visibility_history = {}
        if exists and day:
            try:
                visibility_history = visibility_archive_removals(day, current_cards_text, wikitext)
            except Exception as exc:
                # A ausência do link histórico não deve impedir a limpeza.
                print("⚠️ Histórico de visibilidade indisponível:", type(exc).__name__)
        response = wikimedia_session.post(WIKIPEDIA_API, data=payload, timeout=35)
        response.raise_for_status()
        data = response.json()
        error = data.get("error")
        if isinstance(error, dict) and error.get("code") in {"notloggedin", "assertuserfailed", "assertnameduserfailed", "badtoken", "invalidcsrf", "assertbotfailed"}:
            if not wikimedia_login():
                raise RuntimeError("Sessão wiki expirada e relogin falhou: " + str(error))
            payload["token"] = get_wikimedia_csrf_token()
            payload["assertuser"] = wikimedia_authenticated_user
            response = wikimedia_session.post(WIKIPEDIA_API, data=payload, timeout=35)
            response.raise_for_status()
            data = response.json()
        if data.get("error"):
            error = data["error"]
            retry_text = wiki_spamblacklist_retry_text(wikitext, error)
            if retry_text is not None:
                print("🛡️ Spamblacklist detectada; neutralizando somente o termo bloqueado e tentando uma vez.")
                payload["text"] = retry_text
                payload["token"] = get_wikimedia_csrf_token()
                response = wikimedia_session.post(WIKIPEDIA_API, data=payload, timeout=35)
                response.raise_for_status()
                data = response.json()
                if data.get("error"):
                    raise RuntimeError("API edit recusou publicação após retry spam-safe: " + str(data["error"]))
            else:
                raise RuntimeError("API edit recusou publicação: " + str(error))
        edit_result = data.get("edit", {})
        if edit_result.get("result") != "Success":
            raise RuntimeError("API edit não confirmou sucesso: " + str(edit_result))
        if edit_result.get("nochange") is True:
            return {"nochange": True, "newrevid": edit_result.get("newrevid")}
        new_revision_id = edit_result.get("newrevid")
        if not new_revision_id:
            raise RuntimeError(
                "API edit retornou Success sem nochange nem newrevid: "
                + str(edit_result)
            )
        if visibility_history:
            try:
                save_visibility_archive_removals(visibility_history, context["revid"])
            except Exception as exc:
                print("⚠️ Falha ao guardar a referência da versão anterior:", type(exc).__name__)
        return {"nochange": False, "newrevid": new_revision_id}


def process_wiki_write_queue_once():
    if not WIKI_WRITE_ENABLED or wiki_writing_paused():
        return False
    with WIKI_WRITE_LOCK:
        state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": [], "last_attempt": 0})
        pending = state.get("pending", [])
        if wiki_writing_paused() or not pending:
            return False
        now = time.time()
        last_any_attempt = float(
            state.get("last_any_attempt") or state.get("last_attempt") or 0
        )
        global_interval_elapsed = (
            now - last_any_attempt >= WIKI_GLOBAL_WRITE_INTERVAL_SECONDS
        )
        due = [
            (-1 if item.get("title") == WIKI_HIGH_RISK_SUMMARY_TITLE
             else 0 if item.get("write_class") == "high_risk" else 1, index, item)
            for index, item in enumerate(pending)
            if now - wiki_last_attempt(
                state, item.get("write_class", "general")
            ) >= wiki_write_interval_seconds(item.get("write_class", "general"))
            and global_interval_elapsed
            and now >= state.get("high_risk_write_retry_at", {}).get(item.get("title"), 0)
            and (item.get("title") != WIKI_HIGH_RISK_SUMMARY_TITLE or "published_main_counts" in state)
            and (item.get("title") != WIKI_HIGH_RISK_PANEL_STATUS_TITLE
                 or now - state.get("review_status_last_edit_at", 0) >= WIKI_HIGH_RISK_PANEL_STATUS_INTERVAL)
            and (
                item.get("write_class") != "high_risk"
                or not high_risk_writing_paused()
            )
        ]
        if not due:
            return False
        _priority, item_index, item = min(due, key=lambda value: (value[0], value[1]))
        queued_item = item
        if item.get("title") == WIKI_STATISTICS_TITLE and not wiki_statistics_publication_safe(item.get("text")):
            # Discard stale unsafe report; preserve all other queued writes.
            state["pending"].pop(item_index)
            atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
            print("⛔ Relatório de estatísticas inseguro removido da fila; demais publicações preservadas.")
            return False
        try:
            item = prepare_high_risk_write_item(item)
            if item["title"] == WIKI_STATUS_TITLE:
                item = {**item, "text": build_wiki_status_wikitext()}
            outcome = wiki_edit_page(
                item["title"], item["text"], item["summary"],
                write_class=item.get("write_class", "general"),
            )
            success = bool(outcome)
            nochange = bool(outcome.get("nochange")) if isinstance(outcome, dict) else False
        except Exception as exc:
            print("⚠️ Falha na escrita wiki:", safe_exception(exc))
            record_status_operation("wiki_error", wiki_status_write_error(exc))
            state = load_json(WIKI_WRITE_QUEUE_FILE, state)
            state["write_failures"] = [x for x in state.get("write_failures", []) if isinstance(x, (int, float)) and time.time() - x <= 86400][-99:] + [time.time()]
            atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
            # Notificação única da primeira falha, persistente entre reinícios.
            if queued_item.get("title") != COPYVIO_TITLE and not state.get("first_error_notified"):
                state = load_json(WIKI_WRITE_QUEUE_FILE, state)
                if not state.get("first_error_notified"):
                    state["first_error_notified"] = True
                    atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
                    send_telegram_message(
                        "⚠️ Primeira falha na publicação wiki: "
                        + html.escape(str(item.get("title", "")))
                        + " — " + html.escape(safe_exception(exc)),
                        parse_mode="HTML",
                    )
            return False
        if success:
            if nochange:
                print("ℹ️ Página wiki já estava sincronizada; nenhuma nova revisão:", item["title"])
            else:
                print(
                    "✅ Publicação wiki confirmada:", item["title"],
                    "| revid=", outcome.get("newrevid"),
                )
            state = load_json(WIKI_WRITE_QUEUE_FILE, state)
            state["last_success_at"] = time.time()
            if item["title"] == WIKI_STATUS_TITLE:
                state["status_notice_pending"] = False
            if not nochange and item["title"] == WIKI_HIGH_RISK_PANEL_STATUS_TITLE:
                state["review_status_last_edit_at"] = state["last_success_at"]
            if not nochange:
                edits = state.get("status_wiki_edits", {})
                cutoff = state["last_success_at"] - STATUS_WINDOW_SECONDS
                state["status_wiki_edits"] = {
                    **{key: stamp for key, stamp in edits.items() if stamp >= cutoff},
                    str(outcome["newrevid"]): state["last_success_at"],
                }
                state.setdefault("status_edits_since", state["last_success_at"])
            state.setdefault("published_hashes", {})[item["title"]] = hashlib.sha256(
                item["text"].encode("utf-8")
            ).hexdigest()
            if item["title"] == WIKI_HIGH_RISK_TITLE:
                state["published_main_counts"] = item["main_counts"]
            state.get("high_risk_write_retry_at", {}).pop(item["title"], None)
            remember_high_risk_archive_existence(state, item["title"], exists=True)
            atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
            # Never remove a newer, coalesced update of the same page.
            if queued_item in state.get("pending", []):
                state["pending"].remove(queued_item)
                atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
                mark_wiki_page_published(item["title"])
            # A coalesced replacement may already be queued, but the edit just
            # confirmed by the API still published these exact candidates.
            if item["title"] == WIKI_HIGH_RISK_TITLE:
                queue_published_high_risk_summary()
            if item.get("publication_revision_ids"):
                mark_high_risk_candidates_published(
                    item["publication_revision_ids"],
                    published_at=time.time(),
                )
            if item["title"] == WIKI_HIGH_RISK_TITLE or (
                item["title"] == WIKI_HIGH_RISK_SUMMARY_TITLE and not nochange
            ):
                purge_high_risk_main_page()
        return success


def wiki_write_queue_worker():
    last_adjustments_attempt = 0
    adjustments_ready = False
    next_review_status_check = 0
    mark_wiki_page_pending(WIKI_STATUS_TITLE)
    mark_wiki_page_pending(WIKI_STATISTICS_TITLE)
    mark_wiki_page_pending("Usuário:TelesGramBot/Sobre")  # Inventário apenas; sem criação/publicação automática.
    # O agendamento usa relógio persistido: reiniciar não provoca publicação extra.
    initialize_status_coverage()
    while True:
        try:
            if not adjustments_ready and time.time() - last_adjustments_attempt >= 300:
                last_adjustments_attempt = time.time()
                try:
                    wiki_record_release()
                    queue_current_adjustments_log()
                    if high_risk_publish_enabled():
                        queue_wiki_edit(WIKI_HIGH_RISK_HELP_TITLE, build_high_risk_help_wikitext(),
                                        "Atualizando ajuda para revisão de edições de alto risco")
                    adjustments_ready = True
                except Exception as exc:
                    print("⚠️ Falha ao preparar /Ajustes:", safe_exception(exc))
            state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": [], "last_attempt": 0})
            legacy_title = "Usuário:TelesGramBot/Revisores"
            if any(item.get("title") == legacy_title for item in state.get("pending", [])):
                with WIKI_WRITE_LOCK:
                    state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": [], "last_attempt": 0})
                    state["pending"] = [item for item in state.get("pending", []) if item.get("title") != legacy_title]
                    atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
            if (high_risk_publish_enabled() and WIKI_WRITE_ENABLED and not wiki_writing_paused()
                    and time.monotonic() >= next_review_status_check):
                queue_wiki_edit(WIKI_HIGH_RISK_PANEL_STATUS_TITLE, build_review_panel_status(),
                                "Atualizando estado da lista de alto risco")
                next_review_status_check = time.monotonic() + WIKI_HIGH_RISK_PANEL_STATUS_INTERVAL
            last_status = float(state.get("last_status_enqueued") or 0)
            if WIKI_WRITE_ENABLED and not wiki_writing_paused() and time.time() - last_status >= WIKI_STATUS_INTERVAL_SECONDS:
                queue_wiki_edit(
                    WIKI_STATISTICS_TITLE,
                    build_wiki_statistics_wikitext(),
                    "Atualizando estatísticas agregadas do TelesGramBot",
                )
                queue_wiki_edit(
                    WIKI_STATUS_TITLE,
                    build_wiki_status_wikitext(),
                    "Atualizando status periódico do TelesGramBot",
                )
                with WIKI_WRITE_LOCK:
                    state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": [], "last_attempt": 0})
                    state["last_status_enqueued"] = time.time()
                    atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
            if (state.get("status_notice_pending") and WIKI_WRITE_ENABLED
                    and not wiki_writing_paused()
                    and not any(item.get("title") == WIKI_STATUS_TITLE for item in state.get("pending", []))):
                queue_status_notice_update()
            # As estatísticas são atualizadas junto com o status, respeitando a mesma fila e limite de escrita.
            process_wiki_write_queue_once()
        except Exception as exc:
            record_status_operation("scheduler_error", "Falha no agendador de publicação")
            print("⚠️ Falha no agendador de escrita wiki:", safe_exception(exc))
        time.sleep(5)


def community_events_between(start_ts, end_ts):
    with community_stats_lock:
        return [
            dict(item)
            for item in community_stats.get("events", [])
            if start_ts <= float(item.get("timestamp", 0)) < end_ts
        ]


def wiki_user_link(username):
    if not username:
        return "—"
    name = str(username).replace("|", "&#124;")
    return f"[[Usuário:{name}|{name}]]"


def wiki_page_link(title):
    if not title:
        return "—"
    value = str(title).replace("|", "&#124;")
    return f"[[{value}]]"


def ranking_counts(events, kind, limit=3):
    counts = Counter(
        item.get("actor")
        for item in events
        if item.get("kind") == kind and item.get("actor")
    )
    return counts.most_common(limit)


def ranking_fast_reverters(events, limit=3, minimum=3):
    values = defaultdict(list)
    for item in events:
        if (
            item.get("kind") == "revert"
            and item.get("actor")
            and item.get("latency") is not None
        ):
            values[item["actor"]].append(float(item["latency"]))

    ranking = []
    for actor, times in values.items():
        if len(times) >= minimum:
            ranking.append((actor, median(times), len(times)))

    ranking.sort(key=lambda item: (item[1], -item[2], item[0].casefold()))
    return ranking[:limit]


def wikitext_ranking_table(title, ranking, value_label="Ações"):
    lines = [
        f"=== {title} ===",
        '{| class="wikitable sortable"',
        "! Pos. !! Editor !! " + value_label,
    ]

    medals = ["🥇", "🥈", "🥉"]
    if not ranking:
        lines.append("|-")
        lines.append("| colspan=\"3\" | ''Sem dados suficientes.''")
    else:
        for index, item in enumerate(ranking[:3]):
            actor = item[0]
            value = item[1]
            lines.extend([
                "|-",
                f"| {medals[index]} {index + 1} || {wiki_user_link(actor)} || {value}",
            ])

    lines.append("|}")
    return "\n".join(lines)


def wikitext_fast_reverters_table(ranking):
    lines = [
        "=== Reversões mais rápidas ===",
        "''Mediana do tempo entre o alerta do bot e a detecção da reversão; mínimo de 3 reversões no período.''",
        '{| class="wikitable sortable"',
        "! Pos. !! Editor !! Mediana !! Reversões",
    ]

    medals = ["🥇", "🥈", "🥉"]
    if not ranking:
        lines.extend(["|-", "| colspan=\"4\" | ''Sem dados suficientes.''"])
    else:
        for index, (actor, seconds, count) in enumerate(ranking[:3]):
            lines.extend([
                "|-",
                f"| {medals[index]} {index + 1} || {wiki_user_link(actor)} || "
                f"{format_minutes(seconds)} || {count}",
            ])

    lines.append("|}")
    return "\n".join(lines)


def wikitext_counter_table(title, counter, label, top=10):
    lines = [
        f"=== {title} ===",
        '{| class="wikitable sortable"',
        f"! Pos. !! {label} !! Casos !! Visual",
    ]

    values = counter.most_common(top)
    maximum = values[0][1] if values else 1

    if not values:
        lines.extend(["|-", "| colspan=\"4\" | ''Sem dados suficientes.''"])
    else:
        for index, (name, count) in enumerate(values, 1):
            bars = max(1, round((count / maximum) * 12))
            visual = "█" * bars
            display = (
                wiki_page_link(name)
                if label == "Página"
                else str(name).replace("|", "&#124;")
            )
            lines.extend([
                "|-",
                f"| {index} || {display} || {count} || <code>{visual}</code>",
            ])

    lines.append("|}")
    return "\n".join(lines)


def channel_check_level(percent):
    """
    Classificação simples e transparente da cobertura de resposta observada.
    Não representa visualização do Telegram; mede ações detectadas na Wikipédia.
    """
    if percent >= 85:
        return "Muito alto"
    if percent >= 70:
        return "Alto"
    if percent >= 50:
        return "Moderado"
    if percent >= 30:
        return "Baixo"
    return "Muito baixo"


def channel_capacity_level(percent, pending_count):
    """
    Capacidade observada de absorver a demanda de alertas.
    Usa a fração de alertas elegíveis que recebeu resposta comunitária.
    """
    if percent >= 85 and pending_count <= 3:
        return "Folga"
    if percent >= 70:
        return "Adequada"
    if percent >= 50:
        return "Pressionada"
    return "Sobrecarregada"


def channel_response_metrics(start_ts, end_ts):
    """
    Calcula resposta aos posts realmente publicados pelo bot.

    - alerta: post acompanhado enviado ao Telegram;
    - ação comunitária: revertido por outro editor, patrulhado ou eliminado;
    - autorreversão: resolvida pelo próprio autor, portanto sai da demanda
      comunitária e não melhora artificialmente o índice do canal.
    """
    events = community_events_between(start_ts, end_ts)

    alerts = {}
    actions = {}
    self_reverts = set()
    action_times = []

    for item in events:
        try:
            revision_id = int(item.get("revision_id"))
        except Exception:
            continue

        kind = item.get("kind")

        if kind == "alert":
            alerts[revision_id] = item

        elif kind in ("revert", "patrol", "delete", "resolved_no_action"):
            # Uma revisão conta uma única vez como respondida, mesmo que tenha
            # mais de uma ação posterior.
            previous = actions.get(revision_id)
            if previous is None or float(item.get("timestamp", 0)) < float(previous.get("timestamp", 0)):
                actions[revision_id] = item

        elif kind == "self_revert":
            self_reverts.add(revision_id)

    false_positive_ids = false_positive_revision_ids()

    eligible_ids = [
        revision_id
        for revision_id in alerts
        if revision_id not in self_reverts
        and revision_id not in false_positive_ids
    ]

    handled_ids = [
        revision_id
        for revision_id in eligible_ids
        if revision_id in actions
    ]

    pending_ids = [
        revision_id
        for revision_id in eligible_ids
        if revision_id not in actions
    ]

    for revision_id in handled_ids:
        alert_ts = float(alerts[revision_id].get("timestamp", 0))
        action_ts = float(actions[revision_id].get("timestamp", 0))
        if alert_ts and action_ts >= alert_ts:
            action_times.append(action_ts - alert_ts)

    total = len(alerts)
    eligible = len(eligible_ids)
    handled = len(handled_ids)
    pending = len(pending_ids)
    self_reverted = len(self_reverts.intersection(alerts.keys()))

    reversed_count = sum(
        1
        for revision_id in handled_ids
        if actions[revision_id].get("kind") == "revert"
    )
    patrolled_count = sum(
        1
        for revision_id in handled_ids
        if actions[revision_id].get("kind") == "patrol"
    )
    deleted_count = sum(
        1
        for revision_id in handled_ids
        if actions[revision_id].get("kind") == "delete"
    )
    resolved_no_action = sum(
        1
        for revision_id in handled_ids
        if actions[revision_id].get("kind") == "resolved_no_action"
    )

    handled_pct = handled / eligible * 100 if eligible else 0.0
    pending_pct = pending / eligible * 100 if eligible else 0.0
    median_action = median(action_times) if action_times else None

    period_hours = max((end_ts - start_ts) / 3600.0, 0.001)
    alerts_per_hour = total / period_hours
    actions_per_hour = handled / period_hours

    return {
        "posts": total,
        "eligible": eligible,
        "handled": handled,
        "handled_pct": handled_pct,
        "pending": pending,
        "pending_pct": pending_pct,
        "self_reverted": self_reverted,
        "reversed": reversed_count,
        "patrolled": patrolled_count,
        "deleted": deleted_count,
        "resolved_no_action": resolved_no_action,
        "median_action_seconds": median_action,
        "alerts_per_hour": alerts_per_hour,
        "actions_per_hour": actions_per_hour,
        "check_level": channel_check_level(handled_pct),
        "capacity_level": channel_capacity_level(handled_pct, pending),
    }


def format_channel_response_summary(metrics):
    return (
        f"👀 Posts vistos com desfecho: "
        f"{metrics['handled']}/{metrics['eligible']} "
        f"({format_percent(metrics['handled_pct'])})\n"
        f"↩️ Revertidos: {metrics['reversed']}\n"
        f"🛡️ Patrulhados: {metrics['patrolled']}\n"
        f"✅ Vistos sem ação necessária: {metrics['resolved_no_action']}\n"
        f"🗑️ Eliminados: {metrics['deleted']}\n"
        f"📥 Ainda sem desfecho: {metrics['pending']} "
        f"({format_percent(metrics['pending_pct'])})\n"
        f"↩️ Autorrevertidos: {metrics['self_reverted']} "
        f"(não contam como resposta comunitária)\n"
        f"🔎 Nível de checagem: {metrics['check_level']}\n"
        f"⚙️ Capacidade observada: {metrics['capacity_level']} "
        f"({metrics['actions_per_hour']:.1f} respostas/h para "
        f"{metrics['alerts_per_hour']:.1f} alertas/h)\n"
        f"⏱ Mediana até primeiro desfecho: "
        f"{format_minutes(metrics['median_action_seconds'])}"
    )



def build_wiki_community_report(start_ts, end_ts, period_label):
    events = community_events_between(start_ts, end_ts)
    response_metrics = channel_response_metrics(start_ts, end_ts)
    false_positive_metrics = false_positive_management_metrics(start_ts, end_ts)

    reversions = ranking_counts(events, "revert")
    patrols = ranking_counts(events, "patrol")
    protections = ranking_counts(events, "protect")
    blocks = ranking_counts(events, "block")
    deletions = ranking_counts(events, "delete")
    fast = ranking_fast_reverters(events)

    vandal_pages = Counter()
    vandal_categories = Counter()

    # "revert" e "delete" são tratados como desfechos confirmados dos alertas.
    for item in events:
        if item.get("kind") not in ("revert", "delete"):
            continue
        if item.get("title"):
            vandal_pages[item["title"]] += 1
        for category in item.get("categories") or []:
            vandal_categories[category] += 1

    total_reverts = sum(1 for x in events if x.get("kind") == "revert")
    total_patrols = sum(1 for x in events if x.get("kind") == "patrol")
    total_protections = sum(1 for x in events if x.get("kind") == "protect")
    total_blocks = sum(1 for x in events if x.get("kind") == "block")
    total_deletions = sum(1 for x in events if x.get("kind") == "delete")
    total_resolved_no_action = sum(
        1 for x in events if x.get("kind") == "resolved_no_action"
    )

    return "\n\n".join([
        f"= Relatório de manutenção e análise de edições incorretas — {period_label} =",
        "''Relatório experimental produzido pelo TelesGramBot. "
        "Os rankings descrevem somente eventos observados pelo bot e não devem "
        "ser interpretados como avaliação global de mérito dos editores.''",
        "== Resumo ==",
        '{| class="wikitable"',
        "! Indicador !! Total",
        "|-",
        f"| Reversões detectadas || {total_reverts}",
        "|-",
        f"| Patrulhamentos identificados || {total_patrols}",
        "|-",
        f"| Proteções/alterações de proteção || {total_protections}",
        "|-",
        f"| Bloqueios/rebloqueios || {total_blocks}",
        "|-",
        f"| Eliminações ligadas a alertas || {total_deletions}",
        "|-",
        f"| Vistos sem ação necessária || {total_resolved_no_action}",
        "|-",
        f"| Posts acompanhados pelo canal || {response_metrics['posts']}",
        "|-",
        f"| Posts elegíveis para resposta comunitária || {response_metrics['eligible']}",
        "|-",
        f"| Posts com ação detectada || {response_metrics['handled']} ({format_percent(response_metrics['handled_pct'])})",
        "|-",
        f"| Nível de checagem || {response_metrics['check_level']}",
        "|-",
        f"| Capacidade observada || {response_metrics['capacity_level']}",
        "|-",
        f"| Falsos positivos reportados || {false_positive_metrics['reported']}",
        "|-",
        f"| Falsos positivos com ajuste concluído || {false_positive_metrics['adjusted']}",
        "|-",
        f"| Falsos positivos aguardando ajuste ao fim do período || {false_positive_metrics['backlog']}",
        "|}",
        "== Capacidade de resposta do canal ==",
        '{| class="wikitable"',
        "! Indicador !! Resultado",
        "|-",
        f"| Posts vistos com desfecho || {response_metrics['handled']} de {response_metrics['eligible']} ({format_percent(response_metrics['handled_pct'])})",
        "|-",
        f"| Revertidos || {response_metrics['reversed']}",
        "|-",
        f"| Patrulhados || {response_metrics['patrolled']}",
        "|-",
        f"| Vistos sem ação necessária || {response_metrics['resolved_no_action']}",
        "|-",
        f"| Eliminados || {response_metrics['deleted']}",
        "|-",
        f"| Ainda sem desfecho || {response_metrics['pending']} ({format_percent(response_metrics['pending_pct'])})",
        "|-",
        f"| Autorreversões || {response_metrics['self_reverted']}",
        "|-",
        f"| Alertas por hora || {response_metrics['alerts_per_hour']:.1f}",
        "|-",
        f"| Respostas por hora || {response_metrics['actions_per_hour']:.1f}",
        "|-",
        f"| Mediana até primeira ação || {format_minutes(response_metrics['median_action_seconds'])}",
        "|}",
        "''O Telegram não fornece ao bot uma lista de quem leu cada post. "
        "Por isso, o nível de checagem é uma estimativa baseada em ações "
        "observáveis na Wikipédia, não uma taxa literal de visualização.''",
        "== Gestão de falsos positivos e melhoria do detector ==",
        '{| class="wikitable"',
        "! Indicador !! Resultado",
        "|-",
        f"| Reportados no período || {false_positive_metrics['reported']}",
        "|-",
        f"| Ajustes concluídos no período || {false_positive_metrics['adjusted']}",
        "|-",
        f"| Aguardando ajuste ao fim do período || {false_positive_metrics['backlog']}",
        "|-",
        f"| Taxa de fechamento dos reportados no período || {format_percent(false_positive_metrics['close_rate'])}",
        "|-",
        f"| Mediana entre reporte e ajuste || {format_minutes(false_positive_metrics['median_adjustment_seconds'])}",
        "|}",
        "''Cada falso positivo confirmado alimenta um ciclo de melhoria do detector. "
        "Isso significa revisão e ajuste das regras do bot; não há retreinamento automático do modelo.''",
        "== Reconhecimento de trabalho de manutenção ==",
        wikitext_ranking_table("Mais reversões", reversions, "Reversões"),
        wikitext_fast_reverters_table(fast),
        wikitext_ranking_table("Mais patrulhamentos", patrols, "Patrulhamentos"),
        wikitext_ranking_table("Mais proteções", protections, "Proteções"),
        wikitext_ranking_table("Mais bloqueios", blocks, "Bloqueios"),
        wikitext_ranking_table("Mais eliminações ligadas a alertas", deletions, "Eliminações"),
        "== Onde ocorreram edições incorretas confirmadas ==",
        wikitext_counter_table(
            "Páginas com mais ocorrências",
            vandal_pages,
            "Página",
            top=10,
        ),
        wikitext_counter_table(
            "Categorias mais afetadas",
            vandal_categories,
            "Categoria",
            top=10,
        ),
        "== Metodologia ==",
        "* Reversão: alerta acompanhado pelo bot que recebeu confirmação de reversão.",
        "* Rapidez: mediana do tempo entre publicação do alerta e detecção da reversão; "
        "exige pelo menos três reversões no período.",
        "* Patrulhamento: somente quando o bot consegue relacionar o evento ao registro de patrulha e identificar o executor.",
        "* Proteções, bloqueios e eliminações: baseados nos registros públicos da Wikipédia observados pelo bot.",
        "* Categorias: capturadas da página quando o caso confirmado é processado; podem não estar disponíveis após eliminação.",
        "* Nível de checagem: percentual dos alertas elegíveis que receberam reversão por terceiro, patrulhamento, eliminação ou resolução manual sem ação necessária.",
        "* Patrulhamento: desfecho próprio e separado, indicando que a edição foi marcada como patrulhada na Wikipédia.",
        "* Resolução sem ação necessária: confirmação manual por administrador do canal de que a edição foi vista e não exige intervenção; não é tratada como patrulhamento.",
        "* Falso positivo: edição marcada por administrador como edição válida; o diff entra como exemplo dessa classe no arquivo de padrões.",
        "* Padrões de IA: revertidas/eliminadas são exemplos de edições incorretas; patrulhadas/falsos positivos são exemplos de edições válidas. A semelhança é informativa e não altera o risco nem as regras do detector.",
        "* Faixas de checagem: muito alto ≥85%; alto 70–84%; moderado 50–69%; baixo 30–49%; muito baixo <30%.",
        "* Capacidade observada: folga quando ≥85% e backlog muito pequeno; adequada ≥70%; pressionada 50–69%; sobrecarregada <50%.",
        "* Autorreversões são retiradas da demanda comunitária e não melhoram artificialmente o índice.",
        "* Os dados começam a ser coletados a partir da implantação desta versão; não há reconstrução histórica automática.",
    ])


def wiki_state_label(enabled):
    color = "#006400" if enabled else "#8B0000"
    return f'<span style="color:{color};font-weight:bold">{"Habilitada" if enabled else "Desabilitada"}</span>'


def wiki_safe_username(username):
    # Apenas nomes obtidos de eventos wiki; nunca nomes/IDs de operadores Telegram.
    name = str(username or "").strip()
    if not name or any(ch in name for ch in "\n\r[]{}|<>"):
        return None
    return name[:255]


def wiki_review_events():
    with community_stats_lock:
        return [dict(x) for x in community_stats.get("events", []) if isinstance(x, dict)]


def build_wiki_reviewers_wikitext():
    totals = defaultdict(Counter)
    for event in wiki_review_events():
        kind = event.get("kind")
        if kind not in ("patrol", "delete", "revert"):
            continue
        actor = wiki_safe_username(event.get("actor"))
        if actor:
            totals[actor][kind] += 1
    ranking = sorted(totals.items(), key=lambda x: (-sum(x[1].values()), x[0].casefold()))[:20]
    lines = ["=== Revisores — 20 maiores totais observados ===",
             "''Somente ações públicas da Wikipédia registradas pelo bot; não é um ranking histórico completo. "
             "Os eventos são retidos por até 400 dias. Nenhuma identidade do Telegram é publicada.''",
             '{| class="wikitable sortable"',
             "! Pos. !! Conta da Wikipédia !! Patrulhas !! Eliminações !! Reversões !! Total"]
    for position, (actor, counts) in enumerate(ranking, 1):
        patrol, delete, revert = (counts[k] for k in ("patrol", "delete", "revert"))
        lines += ["|-", f"| {position} || {wiki_user_link(actor)} || {patrol} || {delete} || {revert} || {patrol + delete + revert}"]
    if not ranking:
        lines += ["|-", '| colspan="6" | Nenhuma ação identificada.']
    lines += ["|}", "''Cada evento registrado conta uma vez; ações não observadas não são estimadas.''"]
    return "\n".join(lines)


def wiki_observed_block_status(names):
    """Consulta pública, em lote; falha = não verificado, nunca 'não bloqueada'."""
    result = {name: "Não verificado" for name in names}
    if not names:
        return result
    for offset in range(0, len(names), 50):
        batch = names[offset:offset + 50]
        try:
            _, data = wikimedia_api_get({"action": "query", "format": "json", "formatversion": 2,
                                         "list": "blocks", "bkusers": "|".join(batch), "bklimit": "max",
                                         "bkprop": "user|restrictions"}, timeout=25)
            if data.get("error"):
                continue
            blocks = (data.get("query") or {}).get("blocks", [])
            for name in batch:
                result[name] = "Não bloqueada"
            for block in blocks:
                name = block.get("user")
                if name in result:
                    result[name] = "Bloqueio parcial" if block.get("restrictions") else "Bloqueada"
        except Exception as exc:
            print("⚠️ Falha ao consultar bloqueios para relatório:", safe_exception(exc))
    return result


def build_wiki_observations_wikitext():
    now = time.time()
    with observed_users_lock:
        observations = [dict(item) for item in observed_users.values()
                        if float(item.get("expires_at") or 0) > now]
    observations.sort(key=lambda item: str(item.get("username") or "").casefold())
    names = [name for item in observations if (name := wiki_safe_username(item.get("username")))]
    statuses = wiki_observed_block_status(names)
    lines = ["=== Contas em observação ===", "''Somente contas da Wikipédia. Nenhum observador ou identificador do Telegram é divulgado.''",
             '{| class="wikitable sortable"', "! Conta !! Bloqueio na última consulta !! Tempo restante na geração"]
    for item in observations:
        name = wiki_safe_username(item.get("username"))
        if not name:
            continue
        status = statuses.get(name, "Não verificado")
        color = "#8B0000" if status in ("Bloqueada", "Bloqueio parcial") else ("#006400" if status == "Não bloqueada" else "#8B6508")
        remaining = max(0, int(float(item["expires_at"]) - now))
        lines += ["|-", f'| {wiki_user_link(name)} || <span style="color:{color}">{status}</span> || {remaining // 3600}h {(remaining % 3600) // 60:02d}min']
    if not names:
        lines += ["|-", '| colspan="3" | Nenhuma conta em observação.']
    lines += ["|}"]
    return "\n".join(lines)


# Histórico explícito: nunca inferir notas de versões anteriores.
WIKI_RELEASE_NOTES = {
    "4.2.39": "A lista de falsos positivos no Telegram usa o link do diff quando o caso não tem uma mensagem original.",
    "4.2.38": "Permite reportar falsos positivos em cartões da Wikipédia mesmo quando não há publicação no Telegram.",
    "4.2.37": "A sincronização recupera avaliações manuais recentes em arquivos diários antigos.",
    "4.2.36": "Mantém os cards vistos na lista principal durante a janela de 24 horas e protege os arquivos diários contra retiradas sem registro.",
    "4.2.35": "A lista principal preserva os cards pendentes quando uma publicação vazia não pode ser confirmada.",
    "4.2.34": (
        "Em Ocultações pendentes, os casos prontos têm links diretos para Especial:Eliminar edição, "
        "com as revisões da lista principal e do arquivo diário já selecionadas em links separados."
    ),
    "4.2.33": (
        "A lixeira da lista de alto risco registra a retirada e devolve o editor à Wikipédia. "
        "Abra Ocultações pendentes no cabeçalho para acompanhar a verificação em segundo plano "
        "e retomar o caso mesmo após fechar a página. Quando a retirada é confirmada na lista e "
        "no arquivo diário, o relatório mostra os links para conferir as revisões e confirmar "
        "a ocultação no formulário da Wikipédia."
    ),
    "4.2.31": "Adiciona /visto demais para dar baixa em lote nas pendências sem sumário ocultado explicitamente.",
    "4.2.30": "Distingue a ocultação explícita do sumário da indisponibilidade decorrente de eliminação.",
    "4.2.29": "Limita avisos privados a sumários ocultados e adiciona /visto para dar baixa.",
    "4.2.28": "Mostra o título da página nos avisos privados e vincula a versão anterior do arquivo quando a retirada é confirmada.",
    "4.2.27": "Disponibiliza no Telegram privado a lista de retiradas de conteúdo nos cards e avisos para administradores inscritos.",
    "4.2.26": "Respeita a visibilidade pública dos sumários e dos diffs nos cards e registra retiradas no log interno.",
    "4.2.25": "Exibe o sumário original da edição em um bloco separado acima da prévia do diff nos cards de alto risco.",
    "4.2.24": "Sincroniza o resumo de pendências com os cards da última publicação confirmada da lista principal.",
    "4.2.23": "Faz o painel ler o resumo de pendências do Selet e renova o cache da lista após a publicação do resumo.",
    "4.2.22": "Unifica as contagens de pendências do painel e do Selet.",
    "4.2.21": "Verifica o Estado da lista a cada 20 minutos e só publica mudanças visíveis.",
    "4.2.20": "Prioriza a atualização do resumo de pendências do Selet e o atualiza após avaliações manuais.",
    "4.2.18": "Remove o atalho para o primeiro card pendente e amplia a ajuda da lista de alto risco.",
    "4.2.17": "Retoma o EventStreams após desconexões, evita processar eventos repetidos e distingue as causas no Status.",
    "4.2.16": "Adiciona o painel de revisão, a página de ajuda e um atalho para Suspeitas de cópia.",
    "4.2.15": (
        "Integra a busca da Brave para detectar suspeitas de cópia em artigos e publica "
        "os casos com evidência em uma página própria na Wikipédia. "
        "A página recebe uma edição inicial e o log registra a atividade da busca. "
        "Remove o monitor de criação de contas, seus avisos e comandos no Telegram. "
        "Reúne essas mudanças em um novo anúncio de versão."
    ),
    "4.2.14": "Reclassifica registros recentes e permite indicar as categorias das próximas versões.",
    "4.2.13": "Exibe em UTC todos os horários da página Status.",
    "4.2.12": "Permite retirar cards com conteúdo inadequado da lista e dos arquivos de alto risco.",
    "4.2.11": "Mostra o andamento das avaliações em lote e libera o retorno antes da sincronização externa.",
    "4.2.10": "Mantém links e cores do calendário enquanto os arquivos diários são sincronizados.",
    "4.2.9": "Permite enviar várias avaliações manuais com uma única autenticação.",
    "4.2.8": "Monitora reversões dos cards da Wikipédia independentemente dos alertas do Telegram e atualiza os arquivos afetados.",
    "4.2.7": "Redesenha o painel Status com atividade e incidentes de 24 horas, histórico semanal e comunicado manual. Reduz falsos positivos de reformulações, discussões, separadores e links internos.",
    "4.2.6": "Prioriza candidatas novas já vencidas sobre revalidações adiadas e ordena tentativas adiadas pelo próximo horário, evitando que o backlog atrase a entrada de cards recentes.",
    "4.2.5": "Distingue edição wiki efetiva de resposta sem alteração (nochange), confirma revisões pelo newrevid e marca como publicadas apenas as revisões realmente incluídas na página principal.",
    "4.2.4": "Reconcilia a página principal e os sete arquivos diários mais recentes com o conteúdo remoto, corrige datas de arquivo e mantém pendências recentes na principal; também aceita positivos CoPE-B sem Revert Risk numérico.",
    "4.2.3": "Garante no máximo uma atualização diária do catálogo experimental entre reinícios e instâncias simultâneas, com estado persistente e nova tentativa após falhas.",
    "4.2.2": "Usa cache do modelo experimental de padrões entre atualizações da página principal; o retreinamento e a publicação seguem o ciclo diário. Mantém o aprendizado fora do cálculo de risco e inclui os ajustes de enfileiramento da 4.2.1.",
    "4.2": "Adiciona validação temporal retrospectiva, métricas por domínio, comparação com Revert Risk e comando /validacao. Mantém candidatos com verificação inconclusiva no arquivo e na página principal como pendentes, com controles de avaliação manual; sincroniza arquivos diários, preserva cards resolvidos e colore o índice por pendências e faixa de risco. Sem alteração dos alertas.",
    "4.1": "Amplia o aprendizado por contexto sem limite de exemplos, persiste modelo e catálogo, separa avaliações manuais de falsos positivos e adiciona página de padrões e consultas /padroes, /aprendizado e /analisepadrao. O aprendizado permanece informativo.",
    "2.46": "Tempo de reversão, desfechos, classificações, saúde operacional, tendências e histórico diário de versões.",
    "2.49": "Aprendizagem supervisionada de padrões nos desfechos da lista de alto risco; semelhança informativa, sem alterar a pontuação.",
    "2.50": "Calibração de traduções equivalentes de datas em referências e mudanças exclusivamente de espaços/linhas vazias.",
    "2.51": "Calibração de inclusão isolada de wikilinks e remoção de referências conforme justificativa; correção das notas de versão e atualização do anúncio no Telegram.",
    "2.52": "Controles independentes de pausa e retomada da escrita na Wikipédia em português e na Test Wikipedia, com estado persistente e filas preservadas.",
    "2.53": "Correção do anúncio de versão no Telegram: confirmação de entrega, recuperação de estado incompleto e novas tentativas automáticas após falhas.",
    "2.54": "Calibração de alterações isoladas no número de filhos (+1 com cautela; saltos maiores suspeitos) e acréscimos curtos de prosa contextual, sem validar automaticamente fatos.",
    "2.55": "Cada nova versão publica um anúncio novo no Telegram, preservando mensagens anteriores; confirmação persistente e novas tentativas após falhas, sem republicação retroativa.",
    "2.56": "Proteção contra publicação de estatísticas vazias, descarte de relatórios zerados na fila e preservação do arquivo original quando a leitura falha.",
    "2.57": "Correção da captura das diferenças para a lista de alto risco na Test Wikipedia, com parser compatível com classes adicionais do MediaWiki e fallback pelo conteúdo das revisões.",
    "2.58": "Visualização lado a lado do diferencial, destaque dos trechos alterados e variação em bytes.",
    "2.59": "Saldo de bytes em destaque na segunda linha e reforço da recuperação das atualizações de estado no Telegram.",
    "2.60": "Lista de alto risco da Test Wikipedia passa a aceitar edições acima de 80%; mantém amarelo até 95%, vermelho acima de 95% e azul para revisadas. Corrige a identificação persistente do anúncio de cada nova versão no Telegram.",
    "2.61": "Revisão manual das edições de alto risco por usuários autorizados, com validação de grupos na ptwiki, resolução por revid e opção de desfazer.",
    "2.62": "Revisões manuais consolidadas em uma única página na Test Wiki, usando novas seções para reduzir criação de subpáginas e evitar regravação concorrente; teste temporariamente liberado a todos os usuários.",
    "2.63": "Revisão manual também nos arquivos dos últimos 30 dias, carregamento silencioso fora das páginas de alto risco, atualização prioritária após decisão e limpeza semanal da página única de revisões manuais.",
    "3.0": "Revisão manual segura via OAuth 2.0 Wikimedia: o revisor é autenticado no servidor, grupos da ptwiki são validados no backend, e o TelesGramBot executa as atualizações técnicas na Wiki e no Telegram.",
    "3.08": "Proteção contra spamblacklist nas prévias publicadas na Test Wiki, com neutralização segura de domínios e uma única nova tentativa de escrita quando necessário.",
    "3.09": "Proteção da persistência dos posts acompanhados no Telegram entre deploys e reinícios, com backup e diagnóstico de restauração.",
    "3.10": "Calendário por data com amarelo para dias com revisões pendentes e azul para dias sem pendências; cartões com layout mais estável, percentual maior e data/hora sob o indicador de risco.",
    "3.11": "Correção definitiva das notas de versão no Telegram e registro das mudanças recentes, preservando as melhorias da 3.10.",
    "3.12": "Purge automático da página principal após publicação, percentual de risco mais legível e terminologia pública revisada para edição válida, edição incorreta e risco de erro.",
    "3.13": "Cabeçalho com atalhos centralizados para os sete dias mais recentes, caixas amarelas para dias com pendências e azuis para dias sem pendências.",
    "3.14": "Corrige falha NoneType no registro de alertas do sender e faz decisões manuais na página de revisão resolverem automaticamente a pendência sem ação adicional no Telegram.",
    "3.15": "Corrige o layout da prévia Antes/Depois para conter textos, URLs, referências e sequências longas dentro do cartão, sem alterar as demais funcionalidades da 3.14.",
    "3.16": "Integra o botão Falso positivo da revisão Wiki ao mesmo fluxo de falsos positivos do Telegram, preservando lista e resolução existentes.",
    "3.17": "Aumenta somente o percentual no indicador de risco e consolida reversões por terceiros como exemplos de vandalismo ou erro no aprendizado, mantendo autorreversões excluídas.",
    "3.18": "Amplia novamente o percentual de risco e corrige o alinhamento do indicador para mantê-lo dentro do cartão.",
    "3.19": "Exibe o estado de bloqueio da conta ao lado de Estado enquanto o caso está pendente e congela o último estado após a resolução.",
    "3.20": "Reduz e contém o indicador percentual dentro do cartão de alto risco, preservando legibilidade e demais funções da 3.19.",
    "3.21": "Adiciona monitoramento de páginas novas por heurísticas locais, mantendo Revert Risk apenas para edições de páginas existentes.",
    "3.22": "Corrige o monitoramento de filtros de abuso vigiados, associando cada ocorrência diretamente ao ID do filtro consultado.",
    "3.23": "Restaura as descrições dos anúncios de versão e torna a desmarcação de falso positivo transacional, sem perder a marcação quando a atualização do Telegram falha.",
    "3.24": "Calibra páginas novas com redutores imediatos por interwikis via Wikidata, referências e imagens, exibindo os sinais positivos no alerta.",
    "3.25": "Impede adicionar filtros de abuso privados à vigilância e informa que a restrição decorre dos direitos atuais da conta TelesGramBot.",
    "3.26": "Centraliza a estrutura visual dos cartões de alto risco em uma predefinição reutilizável na TestWiki, reduzindo o wikitext repetido sem alterar revisão, risco ou sincronização.",
    "3.27": "Corrige a passagem de parâmetros para a predefinição de alto risco: pipes usam {{!}} e o temporizador é construído pela própria predefinição, evitando erro de expressão e vazamento de parâmetros no cartão.",
    "3.28": "Neutraliza chaves e pipes do conteúdo variável antes de passá-lo à predefinição, impedindo que wikitext presente no diff encerre a chamada do cartão ou seja interpretado como novos parâmetros.",
    "3.29": "Melhora a separação visual dos cartões com espaçamento, cantos discretos e sombra suave, e evita dupla codificação das entidades HTML exibidas na prévia dos diffs.",
    "3.30": "Adiciona anti-flood aos filtros de abuso vigiados: no máximo um post por combinação filtro e usuário a cada 5 minutos, sem renovar a janela quando ocorrências adicionais são ignoradas.",
    "3.31": "Prioriza no topo da lista de alto risco as edições pendentes, ordenadas pelo maior percentual de risco, recua o indicador percentual da borda direita, liga o nome da conta nos alertas de filtro às contribuições e coloca automaticamente em observação por 6 horas as contas que geram alertas publicados de filtros vigiados; mensagens posteriores dessa observação mantêm o botão Desobservar; e os posts de edições exibem abaixo do sumário a variação em bytes, com indicador verde para acréscimo e vermelho para remoção.",
    "3.32": "Adiciona links para páginas nas confirmações de vigilância no Telegram e cria log administrativo padronizado de alterações em /Ajustes, integrado ao limite global de uma edição por hora na ptwiki.",
    "3.33": "Calibra edições estruturadas legítimas: parâmetros de predefinição, preenchimento de datas, desambiguação de wikilinks e adição de referências válidas passam a reduzir o risco sem mascarar alterações adicionais.",
    "3.34": "Amplia a calibração contextual para wikilinks cosméticos, trocas plausíveis de nomes, mídia e reformatação de infobox, pequenas variações numéricas, grandes adições construtivas com fontes e comentários assinados em discussão; corrige também o redutor de desambiguação da 3.33.",
    "3.35": "Impede que apóstrofos do diferencial alterem a formatação dos cartões seguintes e melhora /Ajustes com data, indicação única de UTC e legenda explicada somente para as categorias.",
    "3.36": "Prepara a lista de alto risco para a ptwiki com fila persistente de duas horas, revalidação comunitária e publicação desativada por padrão até a conclusão do modo de observação.",
    "3.37": "Mantém por sete dias os dados necessários para marcar falsos positivos de alto risco, recupera registros pela cópia persistente e encerra a ação após o prazo.",
    "3.38": "Calibra falsos positivos em comentários assinados, alterações mínimas de texto, referências, wikitexto e mídia em infocaixas.",
    "3.39": "Reduz o risco de comentários benignos em páginas de discussão e de ajuda, edições inocuas na própria página de usuário, ajustes mínimos de pontuação e números em predefinições; reconhece imagens comuns no corpo do artigo e o preenchimento de dados em referências. Registra estas calibrações em /Ajustes e no anúncio do Telegram.",
    "3.40": "Publica um resumo dos cards pendentes da página principal de alto risco, separado nas faixas 81–89%, 90–94% e ≥95%, com atualização quando os totais mudam.",
    "3.41": "Reorganiza os cartões de alto risco com o título separado dos atalhos e botões alinhados em espaços iguais, com cores distintas para Diff, Histórico, Discussão, Contribuições e Bloquear.",
    "3.42": "Move a montagem dos botões para a predefinição dos cartões, usa ligações internas e oculta o indicador externo no botão de bloqueio, mantendo o usuário pré-preenchido.",
    "3.43": "Move Discussão e Contribuições para a segunda fileira e coloca Ações do Selet como terceiro botão da primeira fileira, mantendo a integração funcional e o padrão visual verde do Selet.",
    "3.44": "Aumenta a frequência das edições do bot e limita globalmente as escritas a no máximo três por minuto.",
    "3.45": "Filtros de abuso iniciam observação nas cinco edições seguintes; reversão confirmada inicia observação de seis horas, com botões para observar por seis horas ou encerrar o teste.",
    "3.46": "Contas com escore final de risco igual ou superior a 98% também iniciam a observação teste das cinco edições seguintes.",
    "3.47": "Restaura o botão Desobservar nas confirmações de observação automática e nos alertas de contas observadas durante uma janela teste.",
    "3.48": "Confirma o envio dos alertas de filtros antes de avançar o cursor, mantém cursores independentes por filtro e pagina o AbuseLog para evitar perdas; restaura o botão Desobservar nas observações automáticas e em contas observadas durante o teste.",
    "3.49": "Corrige escopo de variáveis na reconciliação de pendências e na montagem dos alertas acompanhados, restaurando as reconciliações e a publicação de alertas com escore de risco.",
    "3.50": "Monitora criações de contas na ptwiki com aviso curto e link para contribuições; adiciona comandos administrativos no Telegram para pausar, retomar e consultar o estado do monitoramento.",
    "3.51": "Corrige o uso dos comandos do monitoramento de novas contas em conversas e grupos: status disponível para consulta e pausa/retomada autorizadas a administradores do canal configurado.",
    "3.52": "Registra o recebimento, a autorização e o resultado dos comandos de monitoramento de novas contas para facilitar o diagnóstico de mensagens que não chegam ao bot.",
    "3.53": "Ao parar uma observação teste pelo botão, atualiza o alerta original com esse estado e mantém a confirmação separada, identificando nela quem solicitou a parada.",
    "3.54": "Corrige a extração de contas recém-criadas aceitando o namespace localizado Usuário(a): e registra eventos newusers sem título reconhecido; contas temporárias com nome iniciado por ~ continuam excluídas.",
    "3.55": "Monitora diretamente o registro Special:Log/newusers pela Action API, com cursor persistente e paginação para não depender da entrega de eventos de log pelo EventStreams; contas temporárias continuam excluídas.",
    "3.56": "Restaura no cabeçalho das edições de alto risco o aviso para instalar o gadget de revisão e habilitar os botões de revisão e as ações do Selet.",
    "3.57": "Substitui o aviso textual pela transclusão da subpágina /Instruções, posicionada abaixo do bloco completo de navegação por arquivos e datas.",
    "3.58": "Limpa os elementos flutuantes após a transclusão de /Instruções para manter o título e o conteúdo principal em largura total.",
    "3.59": "Adiciona avaliação experimental do CoPE-B às postagens que já seriam publicadas, com limite local persistente de chamadas; o Revert Risk e os critérios atuais continuam determinando o risco e os alertas.",
    "4.0": "Inicia o piloto do CoPE-B em modo sombra: acrescenta avaliação independente às edições e permite que classificações positivas sejam publicadas no Telegram e na lista de alto risco da wiki mesmo abaixo dos limiares do Revert Risk; não altera os percentuais, mantém o atraso e os controles de escrita da wiki, não impõe teto local de chamadas e respeita HTTP 429 da Zentropi.",
}
WIKI_RELEASE_HISTORY_FILE = data_path("wiki_release_history.json")


def telegram_page_link_html(title):
    """Link HTML seguro para uma página da Wikipédia em português."""
    clean_title = normalize_page_title(title) or str(title or "").strip()
    encoded_title = quote(clean_title.replace(" ", "_"), safe="/:()")
    url = f"https://pt.wikipedia.org/wiki/{encoded_title}"
    return f'<a href="{html.escape(url, quote=True)}">{html.escape(clean_title)}</a>'


def fetch_wiki_page_wikitext(title):
    """Lê o wikitext atual de uma subpágina autorizada; página ausente retorna vazio."""
    if not wiki_title_is_allowed(title):
        raise PermissionError("Título wiki não autorizado")
    _response, data = wikimedia_api_get({
        "action": "query", "format": "json", "formatversion": 2,
        "prop": "revisions", "titles": title, "rvprop": "content", "rvslots": "main",
    })
    if data.get("error"):
        raise RuntimeError("Falha ao ler página wiki: " + str(data["error"]))
    pages = ((data or {}).get("query") or {}).get("pages") or []
    if not pages or pages[0].get("missing"):
        return ""
    revisions = pages[0].get("revisions") or []
    if not revisions:
        return ""
    slot = (revisions[0].get("slots") or {}).get("main") or {}
    return str(slot.get("content") or "")


WIKI_RELEASE_CATEGORIES = {
    "4.2.39": ("TG", "FIX"),
    "4.2.38": ("WIKI-UI", "FIX"),
    "4.2.37": ("WIKI-UI", "FIX"),
    "4.2.36": ("WIKI-UI", "FIX"),
    "4.2.35": ("WIKI-UI", "FIX"),
    "4.2.34": ("WIKI-UI", "TG"),
    "4.2.33": ("WIKI-UI", "TG"),
    "4.2.31": ("TG",),
    "4.2.30": ("TG", "FIX"),
    "4.2.29": ("TG",),
    "4.2.28": ("TG", "SEC"),
    "4.2.27": ("TG", "SEC"),
    "4.2.26": ("SEC", "FIX"),
    "4.2.25": ("WIKI-UI",),
    "4.2.24": ("FIX", "WIKI-UI"),
    "4.2.23": ("FIX", "WIKI-UI"),
    "4.2.22": ("FIX", "WIKI-UI"),
    "4.2.21": ("WIKI-UI",),
    "4.2.20": ("FIX", "WIKI-UI"),
    "4.2.18": ("WIKI-UI",),
    "4.2.17": ("FIX", "CORE"),
    "4.2.16": ("WIKI-UI",),
    "4.2.15": ("WIKI-UI", "TG", "FIX"),
    "4.2.14": ("WIKI-UI",),
    "4.2.13": ("WIKI-UI",),
    "4.2.12": ("WIKI-UI",),
    "4.2.11": ("WIKI-UI", "CORE"),
    "4.2.10": ("FIX", "WIKI-UI"),
    "4.2.9": ("WIKI-UI",),
    "4.2.8": ("CORE",),
    "4.2.7": ("WIKI-UI", "RISK-CAL"),
    "4.2.6": ("CORE",),
    "4.2.5": ("FIX", "CORE"),
    "4.2.4": ("FIX", "CORE"),
    "4.2.3": ("CORE",),
    "4.2.2": ("CORE",),
    "4.2.1": ("CORE",),
    "4.2": ("METRIC", "WIKI-UI"),
    "4.1": ("CORE", "WIKI-UI", "TG"),
    "4.0": ("CORE",),
    "3.58": ("WIKI-UI",),
    "3.57": ("WIKI-UI",),
    "3.56": ("WIKI-UI",),
}

WIKI_RELEASE_CATEGORY_ICONS = {
    "WIKI-UI": "🖥️", "CORE": "⚙️", "TG": "💬", "FIX": "🐛",
    "METRIC": "📊", "RISK-CAL": "🎯", "SEC": "🛡️", "INFRA": "🚀",
}


def wiki_release_category_labels(categories):
    return " · ".join(
        f"{WIKI_RELEASE_CATEGORY_ICONS.get(category, '📋')} '''{category}'''"
        for category in categories
    )


def reclassify_wiki_adjustments(wikitext):
    """Update only generic labels on known log rows; keep dates and descriptions."""
    pattern = r"""(?m)^(\* <span style="color:#[0-9a-fA-F]{6}">[^\n<]+</span> )⚙️ '''CORE'''( \[v([\d.]+)\][^\n]*)$"""

    def update(match):
        prefix, tail, version = match.groups()
        categories = WIKI_RELEASE_CATEGORIES.get(version)
        # Earlier deployments reused these numbers for the Telegram diff feature.
        if version == "4.2.9" and "imagem das linhas alteradas" in tail:
            categories = ("TG",)
        elif version == "4.2.10" and "imagens de diff" in tail:
            categories = ("FIX", "TG")
        if not categories:
            return match[0]
        return prefix + wiki_release_category_labels(categories) + tail

    return re.sub(pattern, update, wikitext)


def queue_current_adjustments_log():
    """Prepara o registro curto desta versão; a fila global decide quando a ptwiki pode ser editada."""
    marker = f"[v{BOT_VERSION}]"
    current = fetch_wiki_page_wikitext(WIKI_ADJUSTMENTS_TITLE)
    reclassified = reclassify_wiki_adjustments(current)
    if marker in current:
        if reclassified == current:
            return False
        return queue_wiki_edit(
            WIKI_ADJUSTMENTS_TITLE, reclassified,
            "Reclassificando ajustes recentes do TelesGramBot",
        )
    now_utc = datetime.now(timezone.utc).strftime("%d/%m/%Y %H:%M")
    version_entries = {
        "3.32": [
            ("#3366cc", "💬", "TG-WATCH", "CHANGED", "Confirmação de vigilância agora vincula o título à página."),
            ("#14866d", "📋", "WIKI-LOG", "ADDED", "Log administrativo de ajustes integrado à fila global da ptwiki."),
        ],
        "3.33": [
            ("#7a4e00", "🎯", "RISK-CAL", "CHANGED", "Reduz risco em parâmetros wiki, datas preenchidas, links desambiguados e referências estruturadas."),
        ],
        "3.34": [
            ("#7a4e00", "🎯", "RISK-CAL", "CHANGED", "Refina wikilinks, nomes, infoboxes, números, grandes acréscimos com fontes e discussões assinadas."),
            ("#3366cc", "🖥️", "WIKI-UI", "CHANGED", "Ajustes remove ponto duplicado e ganha legenda compacta de códigos e estados."),
            ("#b32424", "🐛", "FIX", "FIXED", "Corrigido redutor de desambiguação da 3.33 no analisador de edições."),
        ],
        "3.35": [
            ("#b32424", "🐛", "FIX", "FIXED", "A prévia Antes/Depois neutraliza apóstrofos sem perder o destaque das diferenças."),
            ("#3366cc", "🖥️", "WIKI-UI", "CHANGED", "Ajustes passa a exibir data e hora, com UTC indicado uma única vez e legenda explicada das categorias."),
        ],
        "3.36": [
            ("#7a4e00", "🎯", "RISK-QUEUE", "ADDED", "Edições de alto risco aguardam duas horas e são revalidadas antes da publicação."),
            ("#3366cc", "🖥️", "WIKI-PT", "CHANGED", "Lista de alto risco preparada para subpáginas controladas da ptwiki, com ativação explícita."),
            ("#b32424", "🛡️", "SAFE-WRITE", "ADDED", "Escritas usam fila única, conflito de edição, maxlag e confirmação de identidade do bot."),
        ],
        "3.39": [
            ("#7a4e00", "🎯", "RISK-CAL", "CHANGED", "Reduz o risco de comentários benignos em discussões e páginas de ajuda, de edições inocuas na própria página de usuário e de ajustes mínimos de pontuação ou números em predefinições."),
            ("#7a4e00", "🎯", "RISK-CAL", "ADDED", "Reconhece inserção ou troca rotineira de imagens no corpo do artigo e preenchimento de metadados em referências, sem penalizar caracteres repetidos próprios de nomes de arquivos ou código wiki."),
            ("#3366cc", "💬", "TG-WATCH", "CHANGED", "Notas específicas desta calibração passam a constar no anúncio de versão do Telegram."),
        ],
        "3.41": [
            ("#3366cc", "🖥️", "WIKI-UI", "CHANGED", "Cards de alto risco recebem atalhos em botões alinhados, com cores próprias e sem depender do tamanho do título."),
        ],
        "3.42": [
            ("#3366cc", "🖥️", "WIKI-UI", "CHANGED", "A predefinição centraliza os botões e remove o indicador externo sem perder o usuário pré-preenchido no formulário de bloqueio."),
        ],
        "3.43": [
            ("#14866d", "S", "SELET", "CHANGED", "Ações do Selet passa à primeira fileira; Discussão e Contribuições ficam apenas junto às ações da conta."),
        ],
        "3.44": [
            ("#3366cc", "⏱️", "WIKI-RATE", "CHANGED", "As edições de alto risco passam a ser mais frequentes, com limite global de até três edições por minuto."),
        ],
    }
    specs = version_entries.get(BOT_VERSION)
    if specs is None:
        categories = WIKI_RELEASE_CATEGORIES.get(BOT_VERSION, ("Sem categoria",))
        labels = wiki_release_category_labels(categories)
        message = WIKI_RELEASE_NOTES.get(BOT_VERSION, "Ajustes internos do bot.")
        entries = [f'* <span style="color:#72777d">{now_utc}</span> {labels} {marker} CHANGED — {message}']
    else:
        entries = [
            f"* <span style=\"color:{color}\">{now_utc}</span> {emoji} '''{code}''' {marker} {status} — {message}"
            for color, emoji, code, status, message in specs[:3]
        ]
    header = "== Registro de ajustes =="
    legend = (
        "<small>'''Categorias:''' "
        "🎯 RISK-CAL = calibração de risco · "
        "💬 TG = Telegram · "
        "🛡️ SEC = segurança · "
        "🖥️ WIKI-UI = interface na Wikipédia · "
        "⚙️ CORE = núcleo do bot · "
        "📊 METRIC = métricas · "
        "🐛 FIX = correções · "
        "🚀 INFRA = infraestrutura.<br>"
        "''Datas e horários em UTC.''</small>"
    )
    body = reclassified.strip()
    if body.startswith(header):
        body = body[len(header):].lstrip()
        body = re.sub(r"^<small>'''Categorias:'''[\s\S]*?</small>\s*", "", body, count=1)
        body = re.sub(r'(?m)^(\*\s*<span\s+style="color:[^"]+">)•\s*', r'\1', body)
    new_text = header + "\n\n" + legend + "\n\n" + "\n".join(entries)
    if body:
        new_text += "\n" + body
    return queue_wiki_edit(
        WIKI_ADJUSTMENTS_TITLE,
        new_text,
        f"Registrando ajustes administrativos do TelesGramBot {BOT_VERSION}",
    )


def wiki_record_release():
    """Registra esta versão no volume persistente, sem duplicar em reinícios."""
    with WIKI_WRITE_LOCK:
        state = load_json(WIKI_RELEASE_HISTORY_FILE, {"releases": []})
        releases = state.get("releases", [])
        if not isinstance(releases, list):
            releases = []
        if not any(isinstance(x, dict) and x.get("build") == BOT_BUILD for x in releases):
            releases.append({"version": BOT_VERSION, "build": BOT_BUILD,
                             "timestamp": time.time(), "notes": WIKI_RELEASE_NOTES.get(BOT_VERSION, "Alterações não descritas para esta versão.")})
            atomic_write_json(WIKI_RELEASE_HISTORY_FILE, {"releases": releases[-150:]})


def status_clock(value):
    if not value:
        return "Sem registro"
    return datetime.fromtimestamp(value, timezone.utc).strftime("%d/%m/%Y às %H:%M:%S UTC")


def initialize_status_coverage():
    with STATUS_OPERATIONS_LOCK:
        state = load_json(STATUS_OPERATIONS_FILE, {})
        if not state.get("since"):
            state["since"] = time.time()
            atomic_write_json(STATUS_OPERATIONS_FILE, state)
    with WIKI_WRITE_LOCK:
        state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": []})
        if not state.get("status_edits_since"):
            state["status_edits_since"] = time.time()
            atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)


def record_status_operation(kind, detail=""):
    # Registra incidentes públicos com descrições controladas.
    try:
        now = time.time()
        with STATUS_OPERATIONS_LOCK:
            state = load_json(STATUS_OPERATIONS_FILE, {})
            state.setdefault("since", now)
            events = [event for event in state.get("events", [])
                      if event["at"] >= now - STATUS_WINDOW_SECONDS]
            outage = state.get("stream_outage")
            if kind == "stream_down":
                if outage:
                    return
                state["stream_outage"] = {"at": now, "detail": detail}
            elif kind == "stream_up":
                if not outage:
                    return
                events.append({"kind": "stream", **outage, "ended": now, "at": now,
                               "started": outage["at"]})
                state.pop("stream_outage", None)
            else:
                events.append({"kind": kind, "at": now, "detail": detail})
            state["events"] = events
            atomic_write_json(STATUS_OPERATIONS_FILE, state)
    except Exception as exc:
        print("⚠️ Falha ao registrar telemetria do Status:", safe_exception(exc))


def wiki_status_write_error(exc):
    if isinstance(exc, requests.Timeout):
        return "Tempo limite da API Wikimedia"
    if isinstance(exc, requests.ConnectionError):
        return "Falha de conexão com a API Wikimedia"
    if isinstance(exc, requests.HTTPError):
        response = exc.response
        return f"Resposta HTTP {response.status_code} da Wikimedia" if response is not None else "Erro HTTP da Wikimedia"
    message = str(exc).casefold()
    for marker, label in (
        ("editconflict", "Conflito de edição"),
        ("maxlag", "Atraso de replicação na Wikimedia"),
        ("protectedpage", "Página protegida"),
        ("spamblacklist", "Filtro de links da Wikipédia"),
        ("autenticar", "Falha de autenticação"),
        ("relogin", "Falha ao renovar a sessão"),
    ):
        if marker in message:
            return label
    return "A escrita não foi confirmada pela API Wikimedia"


def wiki_status_release_wikitext(now):
    entries = load_json(WIKI_RELEASE_HISTORY_FILE, {"releases": []}).get("releases", [])
    rows = []
    for entry in entries:
        try:
            stamp = float(entry["timestamp"])
            if not math.isfinite(stamp) or stamp <= 0 or stamp > now:
                continue
        except (KeyError, TypeError, ValueError):
            continue
        rows.append((stamp, entry))
    rows.sort(key=lambda row: row[0], reverse=True)
    current = next((row for row in rows if row[1].get("build") == BOT_BUILD), None)
    description = current[1].get("notes") if current else WIKI_RELEASE_NOTES.get(BOT_VERSION)
    stamp = status_clock(current[0]) if current else "Data ainda não registrada"
    lines = ["== Versão em execução ==", f"'''{BOT_VERSION}''' · {stamp}",
             wiki_safe_text(description), "=== Atualizações dos últimos sete dias ==="]
    recent = [row for row in rows if now - row[0] <= 7 * STATUS_WINDOW_SECONDS and row != current]
    lines.extend(f"* {status_clock(moment)} · '''{wiki_safe_text(entry.get('version'))}''' — {wiki_safe_text(entry.get('notes'))}"
                 for moment, entry in recent)
    if not recent:
        lines.append("Nenhuma outra versão registrada no período.")
    return lines


def wiki_status_card_counts(cutoff, now):
    with high_risk_candidates_lock:
        published = {
            str(item.get("revision_id") or key): item.get("published_at")
            for key, item in _high_risk_candidate_state()["items"].items()
            if isinstance(item, dict)
        }
    records = ptwiki_publishable_high_risk_records()
    for record in records:
        if record.get("published_at"):
            published.setdefault(str(record["revision_id"]), record["published_at"])
    posted = sum(isinstance(stamp, (float, int)) and cutoff <= stamp <= now
                 for stamp in published.values())
    resolved = 0
    for record in records:
        first_publication = published.get(str(record.get("revision_id")))
        _, _, stamp = high_risk_action(record)
        if isinstance(stamp, str):
            try:
                stamp = datetime.fromisoformat(stamp.replace("Z", "+00:00")).timestamp()
            except ValueError:
                continue
        if (isinstance(stamp, (int, float)) and cutoff <= stamp <= now
                and isinstance(first_publication, (float, int)) and first_publication <= stamp):
            resolved += 1
    return posted, resolved


def wiki_status_incidents(now, telemetry, state):
    cutoff = now - STATUS_WINDOW_SECONDS
    events = [event for event in telemetry.get("events", []) if cutoff <= event["at"] <= now]
    outage = telemetry.get("stream_outage")
    stream = [event for event in events if event["kind"] == "stream"]
    disconnected_seconds = sum(event["ended"] - max(cutoff, event["started"]) for event in stream)
    if outage:
        disconnected_seconds += now - max(cutoff, outage["at"])
    lines = ["== Incidentes nas últimas 24 horas =="]
    since = telemetry.get("since")
    if not since or since > cutoff:
        lines.append(f"''Cobertura dos incidentes desde {status_clock(since)}.''" if since
                     else "''Registro de incidentes ainda não iniciado.''")
    lines.extend([
        '{| class="wikitable"',
        "! Componente !! Ocorrências !! Último registro",
    ])
    last_stream = outage or (stream[-1] if stream else None)
    event_label = "Nenhuma interrupção registrada"
    if last_stream:
        recovered = f"reconectado às {status_clock(last_stream['ended'])}" if not outage else "em andamento"
        event_label = f"{last_stream['detail']} · desde {status_clock(last_stream.get('started', last_stream['at']))} · {recovered}"
    duration = int(disconnected_seconds)
    lines.extend(["|-", f"| EventStreams || {len(stream) + bool(outage)} · {duration // 60} min {duration % 60} s sem conexão || {event_label}"])
    for title, kinds in (("Escrita na Wikipédia", {"wiki_error", "wiki_blocked"}),
                         ("Telegram", {"telegram_error"}),
                         ("Análise e publicação", {"analysis_error", "scheduler_error"})):
        failures = [event for event in events if event["kind"] in kinds]
        latest = "Nenhuma falha registrada"
        count = len(failures)
        if title == "Escrita na Wikipédia":
            legacy = [stamp for stamp in state.get("write_failures", [])
                      if isinstance(stamp, (int, float)) and cutoff <= stamp < (since or now)]
            count += len(legacy)
            if legacy:
                latest = f"{status_clock(max(legacy))} · causa não registrada"
        if failures:
            event = failures[-1]
            latest = f"{status_clock(event['at'])} · {event['detail']}"
        lines.extend(["|-", f"| {title} || {count} || {latest}"])
    return lines + ["|}"]


def wiki_status_pages():
    groups = (
        ("Painel e relatórios", (WIKI_STATUS_TITLE, WIKI_STATISTICS_TITLE, WIKI_ADJUSTMENTS_TITLE, WIKI_PATTERN_TITLE)),
        ("Edições de alto risco", (WIKI_HIGH_RISK_TITLE, WIKI_HIGH_RISK_ARCHIVE_INDEX_TITLE,
                                    WIKI_HIGH_RISK_HEADER_TITLE, WIKI_HIGH_RISK_SUMMARY_TITLE,
                                    WIKI_HIGH_RISK_ENTRY_TEMPLATE_TITLE, WIKI_HIGH_RISK_MANUAL_TITLE)),
    )
    lines = ["== Páginas mantidas pelo bot =="]
    for label, titles in groups:
        links = [f"[[{title}|{title.rsplit('/', 1)[-1].replace('_', ' ')}]]" for title in titles]
        lines.append(f"* '''{label}''': " + " · ".join(links))
    lines.append("* '''Subpáginas por data''': arquivos de alto risco e relatórios diários (AAAA-MM-DD) e mensais (AAAA-MM).")
    lines.append("* '''Criação automática''': " + ("habilitada para os destinos acima, sujeita às regras de criação e ao histórico de eliminação."
                 if WIKI_CREATE_ENABLED else "desabilitada. O bot pode atualizar páginas existentes."))
    return lines


def queue_status_notice_update():
    return queue_wiki_edit(WIKI_STATUS_TITLE, "Atualização do comunicado pendente.",
                          "Atualizando comunicado operacional do TelesGramBot", priority=True)


def set_wiki_status_notice(argument):
    with WIKI_WRITE_LOCK:
        state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": []})
        state["status_notice"] = {"text": argument, "at": time.time()} if argument else None
        state["status_notice_pending"] = True
        atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
        queue_status_notice_update()


def wiki_extended_statistics_wikitext():
    now = time.time()
    with community_stats_lock:
        events = [dict(e) for e in community_stats.get("events", []) if isinstance(e, dict)]
    with detection_stats_lock:
        detections = [dict(d) for d in detection_stats.get("records", []) if isinstance(d, dict)]
    with false_positives_lock:
        fp = [dict(x) for x in false_positives.values()]
    with false_negatives_lock:
        fn = [dict(x) for x in false_negatives.values()]
    # Desfecho prioritário e exclusivo por revisão; nunca equiparar reversão a vandalismo confirmado.
    alerts = {}
    outcomes = defaultdict(set)
    for event in events:
        rid = event.get("revision_id")
        if rid is None:
            continue
        kind = event.get("kind")
        if kind == "alert":
            alerts[rid] = event
        elif kind in ("revert", "self_revert", "patrol", "delete", "resolved_no_action"):
            outcomes[rid].add(kind)
    counts = Counter()
    for rid in alerts:
        kinds = outcomes[rid]
        if "self_revert" in kinds:
            counts["Autorrevertidas"] += 1
        elif "revert" in kinds:
            counts["Revertidas"] += 1
        elif "delete" in kinds or "patrol" in kinds or "resolved_no_action" in kinds:
            counts["Mantidas/revisadas sem reversão"] += 1
        else:
            counts["Pendentes sem desfecho registrado"] += 1
    # Tempo real edição -> reversão quando o detector reteve ambos os timestamps.
    durations = []
    for item in detections:
        try:
            start, end = float(item["posted_at"]), float(item["reverted_at"])
            if 0 <= end - start <= 400 * 86400:
                durations.append(end - start)
        except (KeyError, ValueError, TypeError):
            pass
    med = format_minutes(median(durations)) if durations else "Dados insuficientes"
    pct = f"{100 * sum(x <= 600 for x in durations) / len(durations):.1f}%" if durations else "Dados insuficientes"
    lines = ["=== Tempo até a reversão ===",
        "''Medido do registro do alerta até a reversão identificada, não necessariamente desde a edição original. Somente casos com ambos os horários disponíveis.''",
        f"* Reversões com tempos válidos: {len(durations)}", f"* Mediana: {med}",
        f"* Revertidas em até 10 minutos (entre as reversões com tempo válido): {pct}",
        "=== Destino dos alertas ===",
        "''Amostra: alertas publicados e retidos no histórico comunitário; categorias exclusivas, sem inferir vandalismo confirmado.''"]
    for label in ("Revertidas", "Mantidas/revisadas sem reversão", "Pendentes sem desfecho registrado", "Autorrevertidas"):
        n = counts[label]
        lines.append(f"* {label}: {n} ({100*n/len(alerts):.1f}%)" if alerts else f"* {label}: 0 (sem alertas registrados)")
    lines += ["=== Classificação humana e falsos positivos ===",
        f"* Falsos positivos reportados: {len(fp)}",
        f"* Falsos positivos com ajuste registrado: {sum(bool(x.get('resolved_at')) for x in fp)}",
        f"* Falsos negativos reportados: {len(fn)}",
        f"* Alertas sem classificação humana explícita: {sum(rid not in {x.get('revision_id') for x in fp} for rid in alerts)} (não implica acerto do algoritmo)",
        "* Precisão do algoritmo: não calculável com segurança sem classificação humana completa e amostra representativa.",
        "=== Curiosidades e tendências ===",
        "''Somente alertas observados pelo bot; distribuição não representa todas as edições da Wikipédia. Horário de Brasília.''"]
    tz = ZoneInfo(REPORT_TIMEZONE)
    hours, weekdays, months, pages = Counter(), Counter(), Counter(), Counter()
    for event in alerts.values():
        try:
            dt = datetime.fromtimestamp(float(event["timestamp"]), tz)
        except (KeyError, ValueError, TypeError, OverflowError):
            continue
        hours[f"{dt.hour:02d}:00–{dt.hour:02d}:59"] += 1
        weekdays[("Segunda", "Terça", "Quarta", "Quinta", "Sexta", "Sábado", "Domingo")[dt.weekday()]] += 1
        months[dt.strftime("%Y-%m")] += 1
        if event.get("title"):
            pages[str(event["title"])] += 1
    lines.append("==== Horários ====")
    lines.extend(f"* {key}: {value}" for key, value in sorted(hours.items()))
    lines.append("==== Dias da semana ====")
    lines.extend(f"* {key}: {value}" for key, value in weekdays.most_common())
    lines.append("==== Evolução mensal ====")
    lines.extend(f"* {key}: {value}" for key, value in sorted(months.items()))
    lines.append("==== Artigos/páginas mais sinalizados ====")
    lines.extend(f"* {wiki_page_link(title)}: {count}" for title, count in pages.most_common(10))
    if not alerts:
        lines.append("''Sem alertas suficientes para as distribuições.''")
    return "\n".join(lines)


def wiki_health_snapshot(now):
    cutoff = now - STATUS_WINDOW_SECONDS
    with stream_lock:
        last_event = last_stream_event_at
        connected = stream_connected and last_event is not None and now - last_event <= STREAM_STALL_SECONDS
    state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": []})
    telemetry = load_json(STATUS_OPERATIONS_FILE, {})
    pending = [item for item in state.get("pending", []) if item.get("title") != WIKI_STATUS_TITLE]
    editing = WIKI_WRITE_ENABLED and not wiki_writing_paused()
    last_success = state.get("last_success_at") or 0
    last_write_failed = any(event["kind"] in {"wiki_error", "wiki_blocked"}
                            and event["at"] > max(cutoff, last_success)
                            for event in telemetry.get("events", []))
    oldest = min((item["queued_at"] for item in pending if item.get("queued_at")), default=None)
    stalled_queue = oldest is not None and now - oldest >= WIKI_STATUS_INTERVAL_SECONDS
    healthy = connected and editing and not last_write_failed and not stalled_queue
    return healthy, connected, editing, last_event, state, telemetry, pending, oldest


def build_wiki_status_wikitext():
    now = time.time()
    cutoff = now - STATUS_WINDOW_SECONDS
    healthy, connected, editing, last_event, state, telemetry, pending, oldest = wiki_health_snapshot(now)
    posted, resolved = wiki_status_card_counts(cutoff, now)
    edits = sum(cutoff <= stamp <= now for stamp in state.get("status_wiki_edits", {}).values())
    health = "🟢 Ativo" if healthy else "🟡 Com problemas"
    next_update = (state.get("last_status_enqueued") or now) + WIKI_STATUS_INTERVAL_SECONDS
    edit_since = state.get("status_edits_since")
    lines = [
        "__NOTOC__",
        '{| class="infobox" style="width:20em;max-width:100%;"',
        '! colspan="2" style="text-align:center;" | Atividade nas últimas 24 horas',
        "|-", f"| Edições na Wikipédia || '''{edits}'''",
        "|-", f"| Cards publicados || '''{posted}'''",
        "|-", f"| Cards resolvidos || '''{resolved}'''",
        "|-", '| colspan="2" | <small>Cards com publicação registrada.</small>',
    ]
    if not edit_since or edit_since > cutoff:
        coverage = f"Edições contabilizadas desde {status_clock(edit_since)}." if edit_since else "Registro de edições ainda não iniciado."
        lines.extend(["|-", f'| colspan="2" | <small>{coverage}</small>'])
    lines.extend([
        "|}", f"'''{health}''' · {BOT_VERSION}",
        f"* '''Última atualização do Status''': {status_clock(now)}",
        f"* '''Próxima atualização prevista''': {status_clock(next_update)}",
        "* Se o horário previsto já passou, consulte a data acima para avaliar se o Status está desatualizado.",
        f"* '''EventStreams''': {'com atividade recente' if connected else 'sem atividade recente ou desconectado'} · último evento {status_clock(last_event)}",
        f"* '''Escrita na Wikipédia''': {wiki_state_label(editing)} · última confirmação {status_clock(state.get('last_success_at'))}",
    ])
    notice = state.get("status_notice")
    if notice and notice.get("text"):
        safe = wiki_safe_text(notice["text"]).translate(str.maketrans({
            "{": "&#123;", "}": "&#125;", "_": "&#95;", "~": "&#126;",
        }))
        safe = wiki_preview_spam_safe_text(safe)
        lines.extend(["== Comunicado operacional ==",
                      '<div style="border-inline-start:4px solid #ac6600;padding:.7em 1em;">',
                      f"'''{status_clock(notice['at'])}'''<br />" + "<br />".join(safe.splitlines()),
                      "</div>"])
    lines.extend(wiki_status_incidents(now, telemetry, state))
    lines.extend(["== Fila de publicação ==", f"'''{len(pending)}''' páginas aguardando escrita."])
    if oldest is not None:
        lines.append(f"Item mais antigo na fila desde {status_clock(oldest)}.")
    for item in pending:
        waiting = f" · na fila desde {status_clock(item['queued_at'])}" if item.get("queued_at") else ""
        lines.append(f"* {wiki_page_link(item['title'])}{waiting}")
    lines += wiki_status_release_wikitext(now) + wiki_status_pages()
    return "\n".join(lines)


def build_wiki_statistics_wikitext():
    now = time.time()
    events = wiki_review_events()
    kinds = Counter(x.get("kind") for x in events)
    with false_positives_lock:
        fp_items = [dict(x) for x in false_positives.values()]
    with observed_users_lock:
        observed_count = sum(float(x.get("expires_at") or 0) > now for x in observed_users.values())
    return "\n".join([
        "== Estatísticas do TelesGramBot ==",
        "''Dados observados pelo bot dentro da janela de retenção. Ações não registradas não são estimadas.''",
        "=== Atividade agregada ===",
        f"* Falsos positivos registrados: {len(fp_items)}",
        f"* Falsos positivos com ajuste concluído: {sum(bool(x.get('resolved_at')) for x in fp_items)}",
        f"* Reversões identificadas: {kinds['revert']}",
        f"* Patrulhamentos identificados: {kinds['patrol']}",
        f"* Eliminações identificadas: {kinds['delete']}",
        f"* Resoluções sem ação necessária: {kinds['resolved_no_action']}",
        f"* Contas atualmente observadas: {observed_count}",
        "''Nenhum nome, @ ou identificador de operadores do Telegram é divulgado.''",
        wiki_extended_statistics_wikitext(),
        build_wiki_reviewers_wikitext(),
        build_wiki_observations_wikitext(),
    ])


def build_wiki_daily_and_monthly_previews(now=None):
    tz = ZoneInfo(REPORT_TIMEZONE)
    now = now or datetime.now(tz)

    day_start = now.replace(hour=0, minute=0, second=0, microsecond=0)
    day_end = day_start + timedelta(days=1)
    month_start = day_start.replace(day=1)

    if month_start.month == 12:
        next_month = month_start.replace(
            year=month_start.year + 1,
            month=1,
        )
    else:
        next_month = month_start.replace(month=month_start.month + 1)

    daily_title = WIKI_DAILY_REPORT_PREFIX + day_start.strftime("%Y-%m-%d")
    monthly_title = WIKI_MONTHLY_REPORT_PREFIX + month_start.strftime("%Y-%m")
    mark_wiki_page_pending(daily_title)
    mark_wiki_page_pending(monthly_title)

    daily_text = build_wiki_community_report(
        day_start.timestamp(),
        day_end.timestamp(),
        day_start.strftime("%d/%m/%Y"),
    )
    monthly_text = build_wiki_community_report(
        month_start.timestamp(),
        next_month.timestamp(),
        month_start.strftime("%m/%Y"),
    )

    preview = (
        f"<!-- TÍTULO DIÁRIO: {daily_title} -->\n"
        + daily_text
        + "\n\n"
        + f"<!-- TÍTULO MENSAL: {monthly_title} -->\n"
        + monthly_text
    )

    directory = os.path.dirname(WIKI_REPORT_PREVIEW_FILE)
    if directory:
        os.makedirs(directory, exist_ok=True)

    temp = WIKI_REPORT_PREVIEW_FILE + ".tmp"
    with open(temp, "w", encoding="utf-8") as file:
        file.write(preview)
        file.flush()
        os.fsync(file.fileno())
    os.replace(temp, WIKI_REPORT_PREVIEW_FILE)

    with community_stats_lock:
        community_stats["last_preview_date"] = now.date().isoformat()
    save_community_stats()

    # Chamadas deliberadamente bloqueadas nesta versão. Mantidas aqui para
    # deixar o fluxo de publicação pronto para uma futura liberação explícita.
    if WIKI_WRITE_ENABLED:
        queue_wiki_edit(
            daily_title,
            daily_text,
            "Atualizando relatório diário de manutenção e análise de edições incorretas",
        )
        queue_wiki_edit(
            monthly_title,
            monthly_text,
            "Atualizando painel mensal de manutenção e análise de edições incorretas",
        )

    return daily_title, monthly_title


# =========================================================
# VERSIONAMENTO
# =========================================================

def load_saved_bot_version():
    data = load_json(BOT_VERSION_FILE, {})

    if isinstance(data, dict):
        # Arquivos antigos guardavam apenas `version`. O fallback mantém
        # compatibilidade e faz a primeira build nova ser anunciada.
        build = data.get("build")
        if build:
            return str(build)
        version = data.get("version")
        if version:
            return str(version)

    return None


def save_bot_version(version, build=None):
    atomic_write_json(
        BOT_VERSION_FILE,
        {
            "version": version,
            "build": build or version,
            "updated_at": datetime.now(
                timezone.utc
            ).isoformat()
        }
    )

    print("💾 Versão/build registrada:", version, build or version)


_version_announcement_lock = threading.Lock()


def announce_new_version_if_needed():
    """Publica anúncio NOVO por build, sem editar anúncios de versões anteriores."""
    if not _version_announcement_lock.acquire(blocking=False):
        print("ℹ️ Anúncio de versão já em andamento; tentativa simultânea ignorada.")
        return False
    try:
        state = load_json(BOT_VERSION_FILE, {})
        if not isinstance(state, dict):
            state = {}
        # O ID é a confirmação persistente da build registrada. Não republicar
        # builds já anunciadas nem tentar recuperar anúncios de versões antigas.
        previous_id = state.get("announcement_message_id")
        # A identidade do anúncio inclui versão + build. Assim, mesmo que uma
        # build seja reutilizada por engano em uma versão futura, a nova versão
        # ainda gera uma postagem própria. Reinícios da mesma versão/build não
        # duplicam o anúncio.
        release_key = f"{BOT_VERSION}|{BOT_BUILD}"
        saved_release_key = state.get("announcement_release_key")
        if saved_release_key == release_key and previous_id:
            print("ℹ️ Anúncio desta versão/build já confirmado; ID:", previous_id)
            return True
        notes = WIKI_RELEASE_NOTES.get(BOT_VERSION, "Alterações desta versão não registradas.")
        message = (
            f"🤖 <b>TelesGramBot {html.escape(BOT_VERSION)}</b>\n"
            f"🔧 Build: <code>{html.escape(BOT_BUILD)}</code>\n\n"
            f"<b>Novidades desta versão</b>\n• {html.escape(notes)}"
        )
        # Uma build nova deve sempre usar sendMessage: editMessageText altera
        # o anúncio antigo sem criar postagem visível no final do canal.
        sent = send_telegram_message(message, parse_mode="HTML")
        if not isinstance(sent, dict) or not sent.get("message_id"):
            print("⚠️ Novo anúncio não confirmado pelo Telegram; nova tentativa em 5 minutos.")
            return False
        message_id = int(sent["message_id"])
        print("✅ Novo anúncio publicado:", message_id)
        # Persistir apenas após confirmação da API. Se a persistência falhar,
        # o worker poderá repetir; a mensagem anterior nunca será modificada.
        state.update({"version": BOT_VERSION, "build": BOT_BUILD,
                      "announcement_release_key": release_key,
                      "updated_at": datetime.now(timezone.utc).isoformat(),
                      "announcement_message_id": message_id})
        try:
            atomic_write_json(BOT_VERSION_FILE, state)
        except Exception as exc:
            print("⚠️ Anúncio entregue, mas estado não persistido; pode ser repetido após reinício:", safe_exception(exc))
            return False
        print("✅ Anúncio da versão confirmado e ID persistido:", message_id)
        return True
    finally:
        _version_announcement_lock.release()


def version_announcement_worker():
    """Recupera falhas transitórias sem bloquear EventStreams ou outros workers."""
    while True:
        try:
            if announce_new_version_if_needed():
                return
        except Exception as exc:
            print("⚠️ Falha inesperada no anúncio da versão; nova tentativa em 5 minutos:", safe_exception(exc))
        time.sleep(300)


# =========================================================
# WATCHLIST
# =========================================================

def save_watchlist_snapshot(snapshot):
    atomic_write_json(
        WATCHLIST_FILE,
        sorted(snapshot)
    )

    print(
        "💾 Watchlist salva:",
        len(snapshot),
        "páginas"
    )


def load_watchlist():
    global watched_pages

    data = load_json(WATCHLIST_FILE, [])

    if not isinstance(data, list):
        print("❌ Formato inválido da watchlist.")
        return

    with watchlist_lock:
        watched_pages = {
            str(item)
            for item in data
        }

    print("✅ Watchlist carregada:", len(watched_pages))


def add_watched_page(title):
    with watchlist_lock:
        if title in watched_pages:
            return True, False

        snapshot = set(watched_pages)
        snapshot.add(title)

    try:
        save_watchlist_snapshot(snapshot)
    except Exception as e:
        print("❌ Erro ao salvar watchlist:", safe_exception(e))
        return False, False

    with watchlist_lock:
        watched_pages.add(title)

    return True, True


def remove_watched_page(title):
    with watchlist_lock:
        if title not in watched_pages:
            return True, False

        snapshot = set(watched_pages)
        snapshot.remove(title)

    try:
        save_watchlist_snapshot(snapshot)
    except Exception as e:
        print("❌ Erro ao salvar watchlist:", safe_exception(e))
        return False, False

    with watchlist_lock:
        watched_pages.discard(title)

    return True, True


def is_watched_page(title):
    with watchlist_lock:
        if title in watched_pages:
            return True

    return get_temporary_watch(title) is not None


# =========================================================
# VIGILÂNCIA TEMPORÁRIA DE PÁGINAS
# =========================================================

def temp_watch_key(title):
    return str(title or "").replace("_", " ").strip().casefold()


def save_temporary_watchlist():
    with temporary_watchlist_persist_lock:
        with temporary_watchlist_lock:
            data = list(temporary_watched_pages.values())
        atomic_write_json(TEMP_WATCHLIST_FILE, data)
    print("💾 Vigilâncias temporárias salvas:", len(data))


def load_temporary_watchlist():
    global temporary_watched_pages
    data = load_json(TEMP_WATCHLIST_FILE, [])
    if not isinstance(data, list):
        print("❌ Formato inválido de temporary_watchlist.json")
        return
    now = time.time()
    loaded = {}
    for item in data:
        if not isinstance(item, dict):
            continue
        title = str(item.get("title") or "").strip()
        expires_at = float(item.get("expires_at") or 0)
        if not title or expires_at <= now:
            continue
        loaded[temp_watch_key(title)] = {
            "title": title,
            "expires_at": expires_at,
        }
    with temporary_watchlist_lock:
        temporary_watched_pages = loaded
    print("✅ Vigilâncias temporárias carregadas:", len(loaded))
    try:
        save_temporary_watchlist()
    except Exception:
        pass


def cleanup_expired_temporary_watches():
    now = time.time()
    removed = False
    with temporary_watchlist_lock:
        expired = [
            key for key, item in temporary_watched_pages.items()
            if item.get("expires_at", 0) <= now
        ]
        for key in expired:
            print("⌛ Vigilância temporária expirada:", temporary_watched_pages[key].get("title", key))
            del temporary_watched_pages[key]
            removed = True
    if removed:
        try:
            save_temporary_watchlist()
        except Exception as e:
            print("⚠️ Erro ao salvar expiração de vigilância:", safe_exception(e))


def add_temporary_watched_page(title):
    expires_at = time.time() + TEMP_WATCH_DURATION_SECONDS
    key = temp_watch_key(title)
    with temporary_watchlist_lock:
        previous = temporary_watched_pages.get(key)
        temporary_watched_pages[key] = {
            "title": title,
            "expires_at": expires_at,
        }
    try:
        save_temporary_watchlist()
        return True
    except Exception as e:
        print("❌ Erro ao salvar vigilância temporária:", safe_exception(e))
        with temporary_watchlist_lock:
            if previous is None:
                temporary_watched_pages.pop(key, None)
            else:
                temporary_watched_pages[key] = previous
        return False


def remove_temporary_watched_page(title):
    key = temp_watch_key(title)
    with temporary_watchlist_lock:
        if key not in temporary_watched_pages:
            return True, False
        backup = temporary_watched_pages.pop(key)
    try:
        save_temporary_watchlist()
        return True, True
    except Exception as e:
        print("❌ Erro ao remover vigilância temporária:", safe_exception(e))
        with temporary_watchlist_lock:
            temporary_watched_pages[key] = backup
        return False, False


def get_temporary_watch(title):
    cleanup_expired_temporary_watches()
    with temporary_watchlist_lock:
        item = temporary_watched_pages.get(temp_watch_key(title))
        return dict(item) if item else None


def remove_any_watched_page(title):
    """Remove vigilância permanente e/ou temporária da página."""
    perm_success, perm_removed = remove_watched_page(title)
    temp_success, temp_removed = remove_temporary_watched_page(title)
    return (perm_success and temp_success), (perm_removed or temp_removed)

# =========================================================
# CONTAS OBSERVADAS
# =========================================================

def save_observed_users():
    with observed_users_persist_lock:
        with observed_users_lock:
            data = list(observed_users.values())

        atomic_write_json(
            OBSERVED_USERS_FILE,
            data
        )

    print(
        "💾 Contas observadas salvas:",
        len(data)
    )


def cleanup_expired_observations():
    now = time.time()
    removed = False

    with observed_users_lock:
        expired_keys = [
            key
            for key, item in observed_users.items()
            if item.get("expires_at", 0) <= now
        ]

        for key in expired_keys:
            print(
                "⌛ Observação expirada:",
                observed_users[key].get(
                    "username",
                    key
                )
            )
            del observed_users[key]
            removed = True

    if removed:
        try:
            save_observed_users()
        except Exception as e:
            print(
                "⚠️ Erro ao salvar expirações:",
                safe_exception(e)
            )


def load_observed_users():
    global observed_users

    data = load_json(
        OBSERVED_USERS_FILE,
        []
    )

    if not isinstance(data, list):
        print(
            "❌ Formato inválido de observed_users.json"
        )
        return

    now = time.time()
    loaded = {}

    for item in data:
        if not isinstance(item, dict):
            continue

        username = item.get("username")
        reason = item.get("reason")
        expires_at = item.get("expires_at", 0)

        if (
            not username
            or
            expires_at <= now
        ):
            continue

        loaded[username_key(username)] = {
            "username": username,
            "reason": reason or "",
            "expires_at": expires_at,
            "observer_mention": item.get("observer_mention"),
        }

    with observed_users_lock:
        observed_users = loaded

    print(
        "✅ Contas observadas carregadas:",
        len(loaded)
    )

    try:
        save_observed_users()
    except Exception:
        pass


def observe_user(username, reason=None, observer_mention=None):
    expires_at = (
        time.time()
        +
        OBSERVATION_DURATION_SECONDS
    )

    key = username_key(username)

    with observed_users_lock:
        previous = observed_users.get(key)

        observed_users[key] = {
            "username": username,
            "reason": reason,
            "expires_at": expires_at,
            "observer_mention": observer_mention,
        }

    try:
        save_observed_users()
        return True

    except Exception as e:
        print(
            "❌ Erro ao salvar conta observada:",
            safe_exception(e)
        )

        with observed_users_lock:
            if previous is None:
                observed_users.pop(key, None)
            else:
                observed_users[key] = previous

        return False


def stop_observing_user(username):
    key = username_key(username)

    with observed_users_lock:
        if key not in observed_users:
            return True, False

        backup = observed_users[key]
        del observed_users[key]

    try:
        save_observed_users()
        return True, True

    except Exception as e:
        print(
            "❌ Erro ao salvar remoção:",
            safe_exception(e)
        )

        with observed_users_lock:
            observed_users[key] = backup

        return False, False


def get_observation(username):
    cleanup_expired_observations()

    with observed_users_lock:
        item = observed_users.get(
            username_key(username)
        )

        return dict(item) if item else None


# =========================================================
# OBSERVAÇÃO AUTOMÁTICA APÓS BLOQUEIO
# =========================================================

def save_post_block_observations():
    with post_block_observations_persist_lock:
        with post_block_observations_lock:
            data = list(post_block_observations.values())

        atomic_write_json(
            POST_BLOCK_OBSERVATIONS_FILE,
            data
        )


def load_post_block_observations():
    global post_block_observations

    data = load_json(
        POST_BLOCK_OBSERVATIONS_FILE,
        []
    )

    if not isinstance(data, list):
        print("❌ Formato inválido de post_block_observations.json")
        return

    loaded = {}
    for item in data:
        if not isinstance(item, dict):
            continue

        username = str(item.get("username") or "").strip()
        starts_at = item.get("starts_at")

        try:
            starts_at = float(starts_at)
        except (TypeError, ValueError):
            continue

        if not username:
            continue

        loaded[username_key(username)] = {
            "username": username,
            "starts_at": starts_at,
            "scheduled_at": float(item.get("scheduled_at") or time.time()),
            "source": "block",
        }

    with post_block_observations_lock:
        post_block_observations = loaded

    print(
        "✅ Observações pós-bloqueio carregadas:",
        len(loaded)
    )


def block_expiry_timestamp(event, fallback_change=None):
    candidates = []

    params = event.get("params", {})
    if isinstance(params, dict):
        candidates.append(params.get("expiry"))

    if fallback_change:
        stream_params = fallback_change.get("log_params", {})
        if isinstance(stream_params, dict):
            candidates.append(stream_params.get("expiry"))

    for expiry in candidates:
        if expiry is None:
            continue

        expiry_text = str(expiry).strip()
        if not expiry_text:
            continue

        if expiry_text.casefold() in (
            "infinite",
            "infinity",
            "indefinite",
            "indefinitely",
            "never",
        ):
            return None

        try:
            return datetime.fromisoformat(
                expiry_text.replace("Z", "+00:00")
            ).timestamp()
        except Exception:
            continue

    return None


def schedule_post_block_observation(username, starts_at):
    if not username or is_ip_address(username):
        return False

    key = username_key(username)
    item = {
        "username": username,
        "starts_at": float(starts_at),
        "scheduled_at": time.time(),
        "source": "block",
    }

    with post_block_observations_lock:
        previous = post_block_observations.get(key)
        post_block_observations[key] = item

    try:
        save_post_block_observations()
        return True
    except Exception as e:
        print(
            "❌ Erro ao salvar observação pós-bloqueio:",
            safe_exception(e)
        )
        with post_block_observations_lock:
            if previous is None:
                post_block_observations.pop(key, None)
            else:
                post_block_observations[key] = previous
        return False


def cancel_post_block_observation(username):
    key = username_key(username)

    with post_block_observations_lock:
        previous = post_block_observations.pop(key, None)

    if previous is None:
        return None

    try:
        save_post_block_observations()
    except Exception as e:
        print(
            "⚠️ Erro ao persistir cancelamento pós-bloqueio:",
            safe_exception(e)
        )

    return previous


def start_automatic_observation(username, reason):
    if not username or is_ip_address(username):
        return False

    if not observe_user(username, reason):
        return False

    telegram_queue.put({
        "message": (
            "🔎 Observação automática iniciada\n\n"
            f"👤 {user_contributions_link_html(username)}\n"
            "⏳ Duração: 6 horas\n"
            f"📌 Motivo: {html.escape(reason)}"
        ),
        "title": "Observação automática",
        "parse_mode": "HTML",
        "reply_markup": reversible_action_markup(
            "unobserve",
            username,
            "⛔ Desobservar",
        ),
    })

    print(
        "🔎 Observação automática iniciada:",
        username,
        "|",
        reason
    )
    return True


def activate_due_post_block_observations():
    now = time.time()

    with post_block_observations_lock:
        due = [
            dict(item)
            for item in post_block_observations.values()
            if float(item.get("starts_at") or 0) <= now
        ]

    for item in due:
        username = item.get("username")
        if not username:
            continue

        # Remove primeiro do agendamento. Se a ativação falhar, o item é
        # recolocado para nova tentativa no próximo ciclo.
        removed = cancel_post_block_observation(username)
        if removed is None:
            continue

        if not start_automatic_observation(
            username,
            "término de bloqueio"
        ):
            schedule_post_block_observation(
                username,
                now + 60
            )


def post_block_observation_scheduler():
    print("✅ Agendador de observação pós-bloqueio iniciado.")

    while True:
        try:
            activate_due_post_block_observations()
        except Exception as e:
            print(
                "⚠️ Erro no agendador pós-bloqueio:",
                safe_exception(e)
            )

        time.sleep(15)


def handle_unblock_for_observation(change):
    target = extract_block_target(
        change.get("title") or ""
    )

    if not target or target == "Desconhecido":
        return

    if is_ip_address(target):
        return

    scheduled = cancel_post_block_observation(target)

    # Só inicia automaticamente no desbloqueio se havia uma observação
    # pós-bloqueio programada para aquela conta. Assim, desbloqueios de
    # contas que nunca entraram nessa automação não criam observações.
    if scheduled:
        start_automatic_observation(
            scheduled.get("username") or target,
            "desbloqueio antecipado"
        )


# =========================================================
# CONTAS IGNORADAS TEMPORARIAMENTE
# =========================================================

def save_ignored_users():
    with ignored_users_persist_lock:
        with ignored_users_lock:
            data = list(ignored_users.values())

        atomic_write_json(
            IGNORED_USERS_FILE,
            data
        )

    print(
        "💾 Contas ignoradas salvas:",
        len(data)
    )


def cleanup_expired_ignored_users():
    now = time.time()
    removed = False

    with ignored_users_lock:
        expired_keys = [
            key
            for key, item in ignored_users.items()
            if item.get("expires_at", 0) <= now
        ]

        for key in expired_keys:
            print(
                "⌛ Ignorância temporária expirada:",
                ignored_users[key].get(
                    "username",
                    key
                )
            )
            del ignored_users[key]
            removed = True

    if removed:
        try:
            save_ignored_users()
        except Exception as e:
            print(
                "⚠️ Erro ao salvar expirações "
                "de contas ignoradas:",
                safe_exception(e)
            )


def load_ignored_users():
    global ignored_users

    data = load_json(
        IGNORED_USERS_FILE,
        []
    )

    if not isinstance(data, list):
        print(
            "❌ Formato inválido de ignored_users.json"
        )
        return

    now = time.time()
    loaded = {}

    for item in data:
        if not isinstance(item, dict):
            continue

        username = item.get("username")
        expires_at = item.get("expires_at", 0)

        if (
            not username
            or
            expires_at <= now
        ):
            continue

        loaded[username_key(username)] = {
            "username": username,
            "expires_at": expires_at,
        }

    with ignored_users_lock:
        ignored_users = loaded

    print(
        "✅ Contas ignoradas carregadas:",
        len(loaded)
    )

    try:
        save_ignored_users()
    except Exception:
        pass


def ignore_user(username):
    expires_at = (
        time.time()
        +
        IGNORE_DURATION_SECONDS
    )

    key = username_key(username)

    with ignored_users_lock:
        previous = ignored_users.get(key)

        ignored_users[key] = {
            "username": username,
            "expires_at": expires_at,
        }

    try:
        save_ignored_users()
        return True

    except Exception as e:
        print(
            "❌ Erro ao salvar conta ignorada:",
            safe_exception(e)
        )

        with ignored_users_lock:
            if previous is None:
                ignored_users.pop(key, None)
            else:
                ignored_users[key] = previous

        return False


def stop_ignoring_user(username):
    key = username_key(username)

    with ignored_users_lock:
        if key not in ignored_users:
            return True, False

        backup = ignored_users[key]
        del ignored_users[key]

    try:
        save_ignored_users()
        return True, True

    except Exception as e:
        print(
            "❌ Erro ao salvar remoção "
            "de conta ignorada:",
            safe_exception(e)
        )

        with ignored_users_lock:
            ignored_users[key] = backup

        return False, False


def get_ignored_user(username):
    cleanup_expired_ignored_users()

    with ignored_users_lock:
        item = ignored_users.get(
            username_key(username)
        )

        return dict(item) if item else None


# =========================================================
# LEITURA AUTENTICADA DA API WIKIMEDIA
# =========================================================

def wikimedia_api_get(params, timeout=25, require_auth_when_available=True):
    """
    GET na Action API reutilizando a sessão Bot Password quando ela estiver
    autenticada. Se a sessão expirar, tenta autenticar novamente uma vez.

    Quando não há credenciais/sessão autenticada, preserva o comportamento
    público anterior e faz a consulta anonimamente.
    """
    request_params = dict(params)

    if wikimedia_authenticated and require_auth_when_available:
        # Garante que uma sessão expirada não passe silenciosamente a fazer
        # consultas anônimas, o que é especialmente importante para filtros
        # privados/restritos.
        request_params.setdefault("assert", "user")
        session = wikimedia_session
    else:
        session = requests

    response = session.get(
        WIKIPEDIA_API,
        params=request_params,
        headers=None if session is wikimedia_session else HEADERS,
        timeout=timeout,
    )

    # HTTP 401/403 pode indicar perda da sessão.
    if (
        session is wikimedia_session
        and response.status_code in (401, 403)
    ):
        if wikimedia_login():
            request_params["assert"] = "user"
            response = wikimedia_session.get(
                WIKIPEDIA_API,
                params=request_params,
                timeout=timeout,
            )

    response.raise_for_status()
    data = response.json()

    # Com assert=user, sessão expirada costuma aparecer como erro da API
    # mesmo com HTTP 200. Reautentica uma única vez e repete a chamada.
    error = data.get("error") if isinstance(data, dict) else None
    if (
        session is wikimedia_session
        and isinstance(error, dict)
        and error.get("code") in {
            "assertuserfailed",
            "notloggedin",
            "readapidenied",
        }
    ):
        if wikimedia_login():
            request_params["assert"] = "user"
            response = wikimedia_session.get(
                WIKIPEDIA_API,
                params=request_params,
                timeout=timeout,
            )
            response.raise_for_status()
            data = response.json()

    return response, data


# =========================================================
# FILTROS DE ABUSO
# =========================================================

def normalize_filter_id(value):
    value = str(value).strip().lower()

    if re.fullmatch(r"\d+", value):
        return value

    if re.fullmatch(r"global-\d+", value):
        return value

    return None


def get_abuse_filter_info(filter_id):
    """
    Retorna metadados públicos de filtro local.
    Filtros globais podem não ser consultáveis por este módulo na ptwiki.
    """

    filter_id = normalize_filter_id(filter_id)

    if not filter_id:
        return None

    if filter_id.startswith("global-"):
        return {
            "id": filter_id,
            "description": None,
            "actions": None,
            "global": True,
        }

    try:
        numeric_id = int(filter_id)

        response, data = wikimedia_api_get(
            {
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "abusefilters",
                "abfstartid": numeric_id,
                "abfendid": numeric_id,
                "abfprop": (
                    "id|description|actions|status|private"
                ),
                "abflimit": 1,
            },
            timeout=20,
        )

        if data.get("error"):
            return None

        filters = (
            data
            .get("query", {})
            .get("abusefilters", [])
        )

        if not filters:
            return None

        item = filters[0]

        if str(item.get("id")) != filter_id:
            return None

        return {
            "id": filter_id,
            "description": item.get("description"),
            "actions": item.get("actions"),
            "private": item.get("private"),
            "global": False,
        }

    except Exception as e:
        print(
            "⚠️ Erro ao consultar filtro de abuso",
            filter_id,
            ":",
            safe_exception(e)
        )
        return None


def save_abuse_filters():
    with abuse_filters_lock:
        data = sorted(
            watched_abuse_filters.values(),
            key=lambda x: x["filter_id"]
        )

    atomic_write_json(
        ABUSE_FILTERS_FILE,
        data
    )

    print(
        "💾 Filtros de abuso salvos:",
        len(data)
    )


def load_abuse_filters():
    global watched_abuse_filters

    data = load_json(
        ABUSE_FILTERS_FILE,
        []
    )

    loaded = {}

    if isinstance(data, list):
        for item in data:
            if isinstance(item, str):
                filter_id = normalize_filter_id(item)

                if filter_id:
                    loaded[filter_id] = {
                        "filter_id": filter_id,
                        "added_at": 0,
                        "description": None,
                    }

            elif isinstance(item, dict):
                filter_id = normalize_filter_id(
                    item.get("filter_id", "")
                )

                if not filter_id:
                    continue

                loaded[filter_id] = {
                    "filter_id": filter_id,
                    "added_at": float(
                        item.get("added_at", 0)
                    ),
                    "description": item.get(
                        "description"
                    ),
                }

    with abuse_filters_lock:
        watched_abuse_filters = loaded

    print(
        "✅ Filtros de abuso carregados:",
        len(loaded)
    )


def add_abuse_filter(filter_id):
    filter_id = normalize_filter_id(filter_id)

    if not filter_id:
        return False, False, None

    with abuse_filters_lock:
        if filter_id in watched_abuse_filters:
            return True, False, dict(
                watched_abuse_filters[filter_id]
            )

    info = get_abuse_filter_info(filter_id)

    # Filtro global é aceito mesmo se não conseguirmos ler a descrição.
    if info is None and not filter_id.startswith("global-"):
        return False, False, None

    # Filtros privados locais não são adicionados com os direitos atuais
    # da conta TelesGramBot. Retornamos os metadados para que o chamador
    # possa explicar explicitamente a recusa.
    if info and info.get("private"):
        return False, False, info

    entry = {
        "filter_id": filter_id,
        "added_at": time.time(),
        "description": (
            info.get("description")
            if info
            else None
        ),
    }

    with abuse_filters_lock:
        watched_abuse_filters[filter_id] = entry

    try:
        save_abuse_filters()
    except Exception as e:
        print(
            "❌ Erro ao salvar filtro de abuso:",
            safe_exception(e)
        )

        with abuse_filters_lock:
            watched_abuse_filters.pop(
                filter_id,
                None
            )

        return False, False, None

    return True, True, entry


def remove_abuse_filter(filter_id):
    filter_id = normalize_filter_id(filter_id)

    if not filter_id:
        return True, False

    with abuse_filters_lock:
        if filter_id not in watched_abuse_filters:
            return True, False

        backup = watched_abuse_filters[filter_id]
        del watched_abuse_filters[filter_id]

    try:
        save_abuse_filters()
        return True, True

    except Exception as e:
        print(
            "❌ Erro ao salvar remoção de filtro:",
            safe_exception(e)
        )

        with abuse_filters_lock:
            watched_abuse_filters[filter_id] = backup

        return False, False


def load_abuse_filter_state():
    global abuse_filter_state

    data = load_json(
        ABUSE_FILTER_STATE_FILE,
        {"last_log_id": 0}
    )

    if not isinstance(data, dict):
        data = {"last_log_id": 0}

    try:
        last_log_id = max(0, int(data.get("last_log_id", 0)))
    except Exception:
        last_log_id = 0
    last_log_ids = {}
    raw_per_filter = data.get("last_log_ids", {})
    if isinstance(raw_per_filter, dict):
        for raw_filter_id, raw_log_id in raw_per_filter.items():
            filter_id = normalize_filter_id(raw_filter_id)
            try:
                value = max(0, int(raw_log_id))
            except (TypeError, ValueError):
                continue
            if filter_id:
                last_log_ids[filter_id] = value
    if not last_log_ids and last_log_id:
        # Migra o cursor global legado para os filtros já existentes. Filtros
        # adicionados depois terão cursor próprio desde added_at.
        with abuse_filters_lock:
            last_log_ids = {
                filter_id: last_log_id
                for filter_id in watched_abuse_filters
            }

    with abuse_state_lock:
        abuse_filter_state = {
            "last_log_id": last_log_id,
            "last_log_ids": last_log_ids,
        }

    print(
        "✅ Último AbuseLog processado:",
        last_log_id
    )


def save_abuse_filter_state(last_log_id, filter_id=None):
    with abuse_state_lock:
        log_id = int(last_log_id)
        abuse_filter_state["last_log_id"] = max(
            int(abuse_filter_state.get("last_log_id", 0)), log_id
        )
        if filter_id:
            filter_id = normalize_filter_id(filter_id)
            if filter_id:
                cursors = abuse_filter_state.setdefault("last_log_ids", {})
                cursors[filter_id] = max(int(cursors.get(filter_id, 0)), log_id)

        data = dict(
            abuse_filter_state
        )
        data["last_log_ids"] = dict(abuse_filter_state.get("last_log_ids", {}))

    atomic_write_json(
        ABUSE_FILTER_STATE_FILE,
        data
    )


def extract_abuse_filter_id(entry):
    # A API atual pode devolver "filter" como a descrição do filtro e
    # "filter_id" vazio, mesmo quando aflfilter=<id> foi usado.
    # Quando a consulta foi feita para um filtro específico, o monitor
    # anota esse ID em "_watched_filter_id".
    for value in (
        entry.get("_watched_filter_id"),
        entry.get("filter_id"),
        entry.get("filter"),
    ):
        if isinstance(value, dict):
            value = (
                value.get("id")
                or
                value.get("name")
            )

        if value is None:
            continue

        normalized = normalize_filter_id(value)
        if normalized:
            return normalized

    return None


def abuse_filter_log_url(log_id):
    return (
        "https://pt.wikipedia.org/wiki/"
        f"Special:AbuseLog/{quote(str(log_id), safe='')}"
    )


def abuse_filter_page_url(filter_id):
    if str(filter_id).startswith("global-"):
        numeric = str(filter_id).split("-", 1)[1]
        return (
            "https://meta.wikimedia.org/wiki/"
            f"Special:AbuseFilter/{quote(numeric, safe='')}"
        )

    return (
        "https://pt.wikipedia.org/wiki/"
        f"Special:AbuseFilter/{quote(str(filter_id), safe='')}"
    )


def format_abuse_filter_message(entry, watched_info):
    log_id = entry.get("id") or entry.get("logid")
    filter_id = extract_abuse_filter_id(entry) or "?"

    description = (
        watched_info.get("description")
        if watched_info
        else None
    )

    user = entry.get("user") or "Desconhecido"
    title = entry.get("title") or "Sem título"
    action = entry.get("action") or "não informada"
    result = entry.get("result") or "registro"

    filter_url = abuse_filter_page_url(filter_id)
    log_url = abuse_filter_log_url(log_id)

    header = (
        f'🛡 <a href="{html.escape(filter_url, quote=True)}">'
        f"Filtro de abusos {html.escape(str(filter_id))}</a> "
        "acionado"
    )

    if description:
        description_line = (
            "\n📋 "
            +
            html.escape(str(description))
        )
    else:
        description_line = ""

    return (
        f"{header}"
        f"{description_line}\n\n"
        f"👤 Usuário: {user_contributions_link_html(user)}\n"
        f"📝 Página: {html.escape(str(title))}\n"
        f"⚙️ Ação: {html.escape(str(action))}\n"
        f"🚨 Resultado: {html.escape(str(result))}\n\n"
        f'🔗 <a href="{html.escape(log_url, quote=True)}">'
        "Registro do filtro</a>"
    )


def fetch_abuse_log_entries(
    filter_ids,
    after_log_id=0,
    after_log_id_by_filter=None,
    added_at_by_filter=None,
):
    all_entries = []
    after_log_id_by_filter = after_log_id_by_filter or {}
    added_at_by_filter = added_at_by_filter or {}

    # Consulta cada filtro separadamente. Além de simplificar a associação,
    # isso contorna uma mudança da API em que o AbuseLog pode devolver
    # "filter" como descrição e "filter_id" vazio. Como a requisição abaixo
    # é exclusiva para um ID, podemos associar a entrada com segurança ao
    # filtro solicitado sem depender desses campos da resposta.
    for filter_id in filter_ids:
        filter_id = normalize_filter_id(filter_id)

        if not filter_id:
            continue

        try:
            base_params = {
                    "action": "query",
                    "format": "json",
                    "formatversion": 2,
                    "list": "abuselog",
                    "aflfilter": filter_id,
                    "afllimit": ABUSE_FILTER_BATCH_LIMIT,
                    "afldir": "older",
                    "aflprop": (
                        "ids|filter|user|title|action|"
                        "result|timestamp|hidden|revid"
                    ),
            }
            continuation = {}
            added_at_cutoff = float(added_at_by_filter.get(filter_id, 0) or 0)
            filter_cursor = int(after_log_id_by_filter.get(filter_id, 0) or 0)
            while True:
                params = dict(base_params)
                params.update(continuation)
                _response, data = wikimedia_api_get(params, timeout=30)

                if data.get("error"):
                    print(
                        "⚠️ AbuseLog API | filtro",
                        filter_id,
                        ":",
                        data["error"]
                    )
                    break

                entries = (data.get("query", {}).get("abuselog", []))
                reached_cursor = False
                reached_added_at = False
                for entry in entries:
                    if not isinstance(entry, dict):
                        continue
                    try:
                        item_id = int(entry.get("id") or entry.get("logid") or 0)
                    except (TypeError, ValueError):
                        item_id = 0
                    if item_id and item_id <= filter_cursor:
                        reached_cursor = True
                        continue
                    event_ts = parse_mw_timestamp(entry.get("timestamp"))
                    before_watch_start = bool(
                        event_ts is not None
                        and added_at_cutoff
                        and event_ts < added_at_cutoff - 2
                    )
                    if before_watch_start:
                        reached_added_at = True
                    item = dict(entry)
                    item["_watched_filter_id"] = filter_id
                    item["_before_watch_start"] = before_watch_start
                    all_entries.append(item)

                if reached_cursor or reached_added_at or not entries:
                    break
                continuation = data.get("continue") or {}
                if not continuation:
                    break

        except Exception as e:
            print(
                "⚠️ Erro ao consultar AbuseLog | filtro",
                filter_id,
                ":",
                safe_exception(e)
            )

    return all_entries


def abuse_filter_user_cooldown_allows(filter_id, username, now=None, commit=True):
    now = time.time() if now is None else float(now)
    key = (
        str(normalize_filter_id(filter_id) or filter_id),
        str(username or "").strip().casefold(),
    )

    # Se a API não trouxer usuário, não agrupamos ocorrências desconhecidas.
    if not key[1]:
        return True

    with abuse_filter_user_cooldowns_lock:
        cutoff = now - ABUSE_FILTER_USER_COOLDOWN_SECONDS
        stale = [
            item_key for item_key, published_at
            in abuse_filter_user_cooldowns.items()
            if float(published_at) < cutoff
        ]
        for item_key in stale:
            abuse_filter_user_cooldowns.pop(item_key, None)

        last_published = abuse_filter_user_cooldowns.get(key)
        if (
            last_published is not None
            and now - float(last_published) < ABUSE_FILTER_USER_COOLDOWN_SECONDS
        ):
            return False

        # A janela só começa quando a publicação no Telegram foi confirmada.
        if commit:
            abuse_filter_user_cooldowns[key] = now
        return True


def save_abuse_filter_test_observations():
    with abuse_filter_test_persist_lock:
        with abuse_filter_test_lock:
            payload = {
                "cases": list(abuse_filter_test_cases.values()),
                "by_user": dict(abuse_filter_test_by_user),
            }
        atomic_write_json(ABUSE_FILTER_TEST_OBSERVATIONS_FILE, payload)


def load_abuse_filter_test_observations():
    global abuse_filter_test_cases, abuse_filter_test_by_user
    data = load_json(ABUSE_FILTER_TEST_OBSERVATIONS_FILE, {})
    if not isinstance(data, dict):
        print("⚠️ Formato inválido de abuse_filter_test_observations.json")
        return

    now = time.time()
    cases = {}
    for item in data.get("cases", []):
        if not isinstance(item, dict) or not item.get("case_id"):
            continue
        try:
            created_at = float(item.get("created_at") or 0)
            remaining = max(0, min(ABUSE_FILTER_TEST_EDIT_LIMIT, int(item.get("remaining", 0))))
        except (TypeError, ValueError):
            continue
        if now - created_at > ABUSE_FILTER_TEST_CASE_RETENTION_SECONDS:
            continue
        cases[str(item["case_id"])] = {
            **item,
            "remaining": remaining,
            "revisions": item.get("revisions") if isinstance(item.get("revisions"), list) else [],
        }

    by_user = {
        str(key): str(case_id)
        for key, case_id in (data.get("by_user") or {}).items()
        if str(case_id) in cases
        and cases[str(case_id)].get("active")
        and cases[str(case_id)].get("remaining", 0) > 0
    }
    with abuse_filter_test_lock:
        abuse_filter_test_cases = cases
        abuse_filter_test_by_user = by_user
    print("✅ Casos de observação de teste carregados:", len(cases))


def start_abuse_filter_test_observation(
    username,
    filter_id,
    log_id,
    trigger_revision_id=None,
    trigger_reason=None,
):
    username = str(username or "").strip()
    key = username_key(username)
    if not key:
        return None

    with abuse_filter_test_lock:
        existing_id = abuse_filter_test_by_user.get(key)
        existing = abuse_filter_test_cases.get(existing_id) if existing_id else None
        if existing and existing.get("active") and existing.get("remaining", 0) > 0:
            return dict(existing)

        case_id = secrets.token_hex(8)
        item = {
            "case_id": case_id,
            "username": username,
            "filter_id": str(filter_id),
            "trigger_log_id": str(log_id),
            "trigger_revision_id": trigger_revision_id,
            "trigger_reason": trigger_reason or f"Filtro de abuso {filter_id} acionado",
            "created_at": time.time(),
            "remaining": ABUSE_FILTER_TEST_EDIT_LIMIT,
            "active": True,
            "stopped": False,
            "revisions": [],
        }
        abuse_filter_test_cases[case_id] = item
        abuse_filter_test_by_user[key] = case_id

    try:
        save_abuse_filter_test_observations()
        return dict(item)
    except Exception as exc:
        print("⚠️ Erro ao salvar observação de teste:", safe_exception(exc))
        with abuse_filter_test_lock:
            abuse_filter_test_cases.pop(case_id, None)
            if abuse_filter_test_by_user.get(key) == case_id:
                abuse_filter_test_by_user.pop(key, None)
        return None


def consume_abuse_filter_test_edit(change):
    username = str(change.get("user") or "").strip()
    key = username_key(username)
    if not key:
        return False

    with abuse_filter_test_lock:
        case_id = abuse_filter_test_by_user.get(key)
        item = abuse_filter_test_cases.get(case_id) if case_id else None
        if not item or not item.get("active") or item.get("remaining", 0) <= 0:
            return False

        event_revision_id = (change.get("revision") or {}).get("new")
        try:
            if (
                item.get("trigger_revision_id") is not None
                and int(event_revision_id) == int(item["trigger_revision_id"])
            ):
                return False
        except (TypeError, ValueError):
            pass

        item["remaining"] = max(0, int(item.get("remaining", 0)) - 1)
        revision_id = event_revision_id
        if revision_id is not None:
            try:
                item.setdefault("revisions", []).append(int(revision_id))
            except (TypeError, ValueError):
                pass
        if item["remaining"] == 0:
            item["active"] = False
            if abuse_filter_test_by_user.get(key) == case_id:
                abuse_filter_test_by_user.pop(key, None)

        change["_abuse_filter_test_case_id"] = case_id
        change["_abuse_filter_test_remaining"] = item["remaining"]

    try:
        save_abuse_filter_test_observations()
    except Exception as exc:
        print("⚠️ Erro ao salvar progresso da observação de teste:", safe_exception(exc))
    return True


def stop_abuse_filter_test_observation(case_id):
    case_id = str(case_id or "")
    with abuse_filter_test_lock:
        item = abuse_filter_test_cases.get(case_id)
        if not item:
            return False, False
        changed = not item.get("stopped")
        item["active"] = False
        item["stopped"] = True
        key = username_key(item.get("username"))
        if abuse_filter_test_by_user.get(key) == case_id:
            abuse_filter_test_by_user.pop(key, None)
    try:
        save_abuse_filter_test_observations()
        return True, changed
    except Exception as exc:
        print("⚠️ Erro ao encerrar observação de teste:", safe_exception(exc))
        return False, False


def get_abuse_filter_test_case(case_id):
    with abuse_filter_test_lock:
        item = abuse_filter_test_cases.get(str(case_id or ""))
        return dict(item) if item else None


def abuse_filter_test_reply_markup(case_id):
    return {
        "inline_keyboard": [
            [{
                "text": "🔎 Observar conta (6h)",
                "callback_data": f"abuseobserve:{case_id}",
            }],
            [{
                "text": "🛑 Parar observação teste",
                "callback_data": f"stoptestcase:{case_id}",
            }],
        ]
    }


def escalate_abuse_filter_test_case(case_id, username):
    with abuse_filter_test_lock:
        item = abuse_filter_test_cases.get(str(case_id or ""))
        should_escalate = bool(item and not item.get("stopped"))
        watched_username = (item.get("username") or username) if item else username
    if not should_escalate:
        return False

    ok = observe_user(
        watched_username,
        reason="Edição observada após acionamento de filtro de abuso foi revertida",
    )
    if ok:
        with abuse_filter_test_lock:
            item = abuse_filter_test_cases.get(str(case_id or ""))
            if item:
                item["active"] = False
                item["stopped"] = True
                key = username_key(item.get("username"))
                if abuse_filter_test_by_user.get(key) == case_id:
                    abuse_filter_test_by_user.pop(key, None)
        save_abuse_filter_test_observations()
        print("🔎 Observação de teste escalada para 6 horas:", watched_username)
    return ok


def abuse_filter_monitor():
    print("✅ Monitor de filtros de abuso iniciado.")

    while True:
        try:
            with abuse_filters_lock:
                filters_snapshot = {
                    key: dict(value)
                    for key, value
                    in watched_abuse_filters.items()
                }

            if not filters_snapshot:
                time.sleep(ABUSE_FILTER_POLL_SECONDS)
                continue

            with abuse_state_lock:
                global_last_log_id = int(abuse_filter_state.get("last_log_id", 0))
                last_log_ids = dict(abuse_filter_state.get("last_log_ids", {}))

            entries = fetch_abuse_log_entries(
                list(filters_snapshot.keys()),
                after_log_id=global_last_log_id,
                after_log_id_by_filter=last_log_ids,
                added_at_by_filter={
                    key: value.get("added_at", 0)
                    for key, value in filters_snapshot.items()
                },
            )

            if not entries:
                time.sleep(ABUSE_FILTER_POLL_SECONDS)
                continue

            def entry_id(item):
                try:
                    return int(
                        item.get("id")
                        or
                        item.get("logid")
                        or
                        0
                    )
                except Exception:
                    return 0

            entries.sort(key=entry_id)

            def commit_processed_log(log_id, filter_id):
                try:
                    save_abuse_filter_state(log_id, filter_id=filter_id)
                    last_log_ids[filter_id] = max(
                        int(last_log_ids.get(filter_id, 0)), int(log_id)
                    )
                    return True
                except Exception as exc:
                    print("⚠️ Erro ao salvar estado do AbuseLog:", safe_exception(exc))
                    return False

            for entry in entries:
                log_id = entry_id(entry)

                if log_id <= 0:
                    continue

                filter_id = extract_abuse_filter_id(
                    entry
                )

                if not filter_id:
                    continue

                filter_cursor = int(last_log_ids.get(filter_id, 0))
                if log_id <= filter_cursor:
                    continue

                watched_info = filters_snapshot.get(
                    filter_id
                )

                if not watched_info:
                    commit_processed_log(log_id, filter_id)
                    continue

                if entry.get("_before_watch_start"):
                    commit_processed_log(log_id, filter_id)
                    continue

                # Evita publicar ocorrências anteriores ao momento
                # em que o filtro foi adicionado à vigilância.
                event_ts = parse_mw_timestamp(
                    entry.get("timestamp")
                )

                added_at = float(
                    watched_info.get(
                        "added_at",
                        0
                    )
                )

                if (
                    event_ts is not None
                    and
                    added_at
                    and
                    event_ts < added_at - 2
                ):
                    commit_processed_log(log_id, filter_id)
                    continue

                username = str(entry.get("user") or "").strip()
                if not abuse_filter_user_cooldown_allows(
                    filter_id,
                    username,
                    now=time.time(),
                    commit=False,
                ):
                    print(
                        "🛡 Filtro de abuso suprimido por anti-flood:",
                        filter_id,
                        "| usuário:",
                        username,
                        "| log:",
                        log_id
                    )
                    commit_processed_log(log_id, filter_id)
                    continue

                # O anti-flood é avaliado antes; somente um alerta publicado
                # inicia (ou mantém) a janela das cinco próximas edições.
                if username:
                    test_case = start_abuse_filter_test_observation(
                        username, filter_id, log_id, entry.get("revid")
                    )
                    if not test_case:
                        print(
                            "⚠️ Não foi possível iniciar observação de teste:",
                            username,
                            "| filtro:",
                            filter_id
                        )
                    else:
                        print(
                            "🧪 Conta em observação de teste pelas próximas edições:",
                            username,
                            "| filtro:",
                            filter_id,
                            "| restantes:",
                            test_case.get("remaining", ABUSE_FILTER_TEST_EDIT_LIMIT),
                        )

                message = format_abuse_filter_message(
                    entry,
                    watched_info
                )

                reply_markup = (
                    abuse_filter_test_reply_markup(test_case["case_id"])
                    if username and test_case else None
                )
                sent = send_telegram_message(
                    message,
                    parse_mode="HTML",
                    reply_markup=reply_markup,
                )
                if not sent:
                    # O cursor não avança sem confirmação do Telegram. Uma
                    # tentativa simples também contorna erros de HTML/botões.
                    plain_message = re.sub(r"<[^>]*>", "", html.unescape(message))
                    sent = send_telegram_message(
                        plain_message,
                        reply_markup=reply_markup,
                    )
                    if sent:
                        print(
                            "⚠️ Alerta de filtro entregue sem formatação/botões:",
                            filter_id,
                            "| log:",
                            log_id,
                        )

                if not sent:
                    print(
                        "❌ Alerta de filtro não confirmado; será tentado novamente:",
                        filter_id,
                        "| log:",
                        log_id,
                    )
                    break

                abuse_filter_user_cooldown_allows(
                    filter_id,
                    username,
                    now=time.time(),
                    commit=True,
                )
                commit_processed_log(log_id, filter_id)

                print(
                    "🛡 Filtro de abuso acionado:",
                    filter_id,
                    "| log:",
                    log_id
                )

        except Exception as e:
            print(
                "❌ Erro no monitor de filtros de abuso:",
                safe_exception(e)
            )

        time.sleep(ABUSE_FILTER_POLL_SECONDS)


# =========================================================
# ESTATÍSTICAS DO DETECTOR NORMAL
# =========================================================

def save_detection_stats():
    with detection_stats_persist_lock:
        with detection_stats_lock:
            data = {
                "records": list(
                    detection_stats.get("records", [])
                ),
                "last_report_date": detection_stats.get(
                    "last_report_date"
                ),
            }

        atomic_write_json(
            DETECTION_STATS_FILE,
            data
        )


def cleanup_detection_stats(save=True):
    cutoff = (
        time.time()
        -
        DETECTION_STATS_RETENTION_DAYS
        * 24
        * 60
        * 60
    )

    removed = False

    with detection_stats_lock:
        records = detection_stats.get(
            "records",
            []
        )

        kept = [
            item
            for item in records
            if float(
                item.get("posted_at", 0)
            ) >= cutoff
        ]

        if len(kept) != len(records):
            detection_stats["records"] = kept
            removed = True

    if removed and save:
        try:
            save_detection_stats()
        except Exception as e:
            print(
                "⚠️ Erro ao limpar estatísticas:",
                safe_exception(e)
            )


def load_detection_stats():
    global detection_stats

    data = load_json(
        DETECTION_STATS_FILE,
        {
            "records": [],
            "last_report_date": None,
        }
    )

    if not isinstance(data, dict):
        data = {
            "records": [],
            "last_report_date": None,
        }

    raw_records = data.get(
        "records",
        []
    )

    loaded_records = []

    if isinstance(raw_records, list):
        for item in raw_records:
            if not isinstance(item, dict):
                continue

            try:
                revision_id = int(
                    item.get("revision_id")
                )
                posted_at = float(
                    item.get("posted_at")
                )
                score = float(
                    item.get("score")
                )
                revert_risk = float(
                    item.get("revert_risk")
                )
            except Exception:
                continue

            reverted_at = item.get(
                "reverted_at"
            )

            if reverted_at is not None:
                try:
                    reverted_at = float(
                        reverted_at
                    )
                except Exception:
                    reverted_at = None

            loaded_records.append(
                {
                    "revision_id": revision_id,
                    "title": item.get("title"),
                    "posted_at": posted_at,
                    "score": score,
                    "revert_risk": revert_risk,
                    "reverted_at": reverted_at,
                }
            )

    with detection_stats_lock:
        detection_stats = {
            "records": loaded_records,
            "last_report_date": data.get(
                "last_report_date"
            ),
        }

    cleanup_detection_stats(save=False)

    print(
        "✅ Registros estatísticos carregados:",
        len(
            detection_stats.get(
                "records",
                []
            )
        )
    )

    try:
        save_detection_stats()
    except Exception:
        pass


def register_detection_stat(
    revision_id,
    title,
    posted_at,
    score,
    revert_risk
):
    try:
        record = {
            "revision_id": int(revision_id),
            "title": title,
            "posted_at": float(posted_at),
            "score": float(score),
            "revert_risk": float(revert_risk),
            "reverted_at": None,
            "patrolled_at": None,
            "resolved_no_action_at": None,
        }
    except Exception:
        return

    with detection_stats_lock:
        records = detection_stats.setdefault(
            "records",
            []
        )

        existing = next(
            (
                item
                for item in records
                if int(
                    item.get(
                        "revision_id",
                        0
                    )
                )
                ==
                record["revision_id"]
            ),
            None
        )

        if existing is None:
            records.append(record)
        else:
            existing.update(record)

    try:
        save_detection_stats()
    except Exception as e:
        print(
            "⚠️ Erro ao salvar estatística:",
            safe_exception(e)
        )


def mark_detection_stat_reverted(
    revision_id,
    reverted_at
):
    changed = False

    with detection_stats_lock:
        for item in detection_stats.get(
            "records",
            []
        ):
            if (
                int(
                    item.get(
                        "revision_id",
                        0
                    )
                )
                ==
                int(revision_id)
            ):
                if item.get(
                    "reverted_at"
                ) is None:
                    item["reverted_at"] = float(
                        reverted_at
                    )
                    changed = True
                break

    if changed:
        try:
            save_detection_stats()
        except Exception as e:
            print(
                "⚠️ Erro ao salvar reversão estatística:",
                safe_exception(e)
            )


def remove_detection_stat(revision_id):
    """Remove uma revisão das estatísticas do detector.

    Usado para autorreversões: elas continuam registradas em posted_edits
    para que a mensagem possa exibir o desfecho, mas não contam como acerto,
    erro ou pendência estatística do detector.
    """
    changed = False

    with detection_stats_lock:
        records = detection_stats.get("records", [])
        kept = []

        for item in records:
            try:
                same_revision = int(item.get("revision_id", 0)) == int(revision_id)
            except Exception:
                same_revision = False

            if same_revision:
                changed = True
                continue

            kept.append(item)

        if changed:
            detection_stats["records"] = kept

    if changed:
        try:
            save_detection_stats()
        except Exception as e:
            print(
                "⚠️ Erro ao remover autorreversão das estatísticas:",
                safe_exception(e)
            )


def format_percent(value):
    return (
        f"{value:.1f}"
        .replace(".", ",")
        +
        "%"
    )


def format_minutes(seconds):
    if seconds is None:
        return "—"

    minutes = max(
        0,
        int(round(seconds / 60))
    )

    if minutes < 60:
        return f"{minutes} min"

    hours = minutes // 60
    remaining = minutes % 60

    if remaining:
        return f"{hours}h {remaining}min"

    return f"{hours}h"


def mark_detection_stat_patrolled(revision_id, patrolled_at):
    changed = False

    with detection_stats_lock:
        for item in detection_stats.get("records", []):
            if int(item.get("revision_id", 0)) == int(revision_id):
                if item.get("patrolled_at") is None:
                    item["patrolled_at"] = float(patrolled_at)
                    changed = True
                break

    if changed:
        try:
            save_detection_stats()
        except Exception as e:
            print(
                "⚠️ Erro ao salvar patrulhamento estatístico:",
                safe_exception(e)
            )


def mark_detection_stat_resolved_no_action(revision_id, resolved_at):
    changed = False

    with detection_stats_lock:
        for item in detection_stats.get("records", []):
            if int(item.get("revision_id", 0)) == int(revision_id):
                if item.get("resolved_no_action_at") is None:
                    item["resolved_no_action_at"] = float(resolved_at)
                    changed = True
                break

    if changed:
        try:
            save_detection_stats()
        except Exception as e:
            print(
                "⚠️ Erro ao salvar resolução estatística:",
                safe_exception(e)
            )


def score_band_summary(records, minimum, maximum):
    items = [
        item
        for item in records
        if float(
            item.get("score", 0)
        ) >= minimum
        and
        float(
            item.get("score", 0)
        ) < maximum
    ]

    total = len(items)
    reverted = sum(
        1
        for item in items
        if item.get("reverted_at") is not None
    )

    percent = (
        reverted / total * 100
        if total
        else 0.0
    )

    return total, reverted, percent


def build_daily_detection_report(
    start_timestamp,
    end_timestamp
):
    with detection_stats_lock:
        records = [
            dict(item)
            for item in detection_stats.get(
                "records",
                []
            )
            if float(
                item.get("posted_at", 0)
            ) >= start_timestamp
            and
            float(
                item.get("posted_at", 0)
            ) < end_timestamp
        ]

    total = len(records)

    reverted_records = [
        item
        for item in records
        if item.get("reverted_at") is not None
    ]

    reverted = len(reverted_records)

    patrolled_records = [
        item
        for item in records
        if item.get("patrolled_at") is not None
        and item.get("reverted_at") is None
    ]
    patrolled = len(patrolled_records)

    resolved_no_action_records = [
        item
        for item in records
        if item.get("resolved_no_action_at") is not None
        and item.get("reverted_at") is None
        and item.get("patrolled_at") is None
    ]
    resolved_no_action = len(resolved_no_action_records)

    pending = max(
        0,
        total - reverted - patrolled - resolved_no_action
    )

    reverted_pct = (
        reverted / total * 100
        if total
        else 0.0
    )

    patrolled_pct = (
        patrolled / total * 100
        if total
        else 0.0
    )

    resolved_no_action_pct = (
        resolved_no_action / total * 100
        if total
        else 0.0
    )

    pending_pct = (
        pending / total * 100
        if total
        else 0.0
    )

    avg_risk = (
        sum(
            float(
                item.get(
                    "revert_risk",
                    0
                )
            )
            for item in records
        )
        /
        total
        *
        100
        if total
        else 0.0
    )

    avg_score = (
        sum(
            float(
                item.get(
                    "score",
                    0
                )
            )
            for item in records
        )
        /
        total
        *
        100
        if total
        else 0.0
    )

    reversal_times = [
        max(
            0,
            float(
                item["reverted_at"]
            )
            -
            float(
                item["posted_at"]
            )
        )
        for item in reverted_records
    ]

    median_reversal = (
        median(reversal_times)
        if reversal_times
        else None
    )

    bands = [
        ("45–59%", 0.45, 0.60),
        ("60–79%", 0.60, 0.80),
        ("80–100%", 0.80, 1.000001),
    ]

    band_lines = []

    for label, minimum, maximum in bands:
        band_total, band_reverted, band_pct = (
            score_band_summary(
                records,
                minimum,
                maximum
            )
        )

        band_lines.append(
            (
                f"• {label}: "
                f"{band_total} alertas • "
                f"{band_reverted} revertidas "
                f"({format_percent(band_pct)})"
            )
        )

    tz = ZoneInfo(REPORT_TIMEZONE)

    start_dt = datetime.fromtimestamp(
        start_timestamp,
        tz
    )

    end_dt = datetime.fromtimestamp(
        end_timestamp,
        tz
    )

    response_metrics = channel_response_metrics(
        start_timestamp,
        end_timestamp
    )
    false_positive_metrics = false_positive_management_metrics(
        start_timestamp,
        end_timestamp
    )

    period_text = (
        start_dt.strftime(
            "%d/%m %H:%M"
        )
        +
        " → "
        +
        end_dt.strftime(
            "%d/%m %H:%M"
        )
        +
        " (Brasília)"
    )

    return (
        "📊 Relatório diário — detector de risco de erro\n\n"
        f"🕐 Período: {period_text}\n\n"
        f"🚨 Alertas de possível edição incorreta: {total}\n"
        f"↩️ Edições revertidas: "
        f"{reverted} ({format_percent(reverted_pct)})\n"
        f"🛡️ Edições patrulhadas: "
        f"{patrolled} ({format_percent(patrolled_pct)})\n"
        f"✅ Resolvidas sem ação necessária: "
        f"{resolved_no_action} ({format_percent(resolved_no_action_pct)})\n"
        f"⏳ Ainda pendentes: "
        f"{pending} ({format_percent(pending_pct)})\n\n"
        f"🤖 Revert Risk médio: "
        f"{format_percent(avg_risk)}\n"
        f"🎯 Score médio final: "
        f"{format_percent(avg_score)}\n"
        f"⏱ Mediana até detecção da reversão: "
        f"{format_minutes(median_reversal)}\n\n"
        "👥 Resposta da comunidade aos posts do canal:\n"
        f"{format_channel_response_summary(response_metrics)}\n\n"
        "🏷 Gestão de falsos positivos:\n"
        f"• Reportados: {false_positive_metrics['reported']}\n"
        f"• Ajustes concluídos: {false_positive_metrics['adjusted']}\n"
        f"• Backlog ao fim do período: {false_positive_metrics['backlog']}\n\n"
        "📈 Por faixa de score:\n"
        +
        "\n".join(band_lines)
        +
        "\n\n"
        "ℹ️ As métricas do detector consideram apenas alertas normais. "
        "A seção de resposta do canal considera todos os posts acompanhados "
        "(detector, contas observadas e páginas vigiadas). "
        "O bot não sabe quem visualizou uma mensagem no Telegram; "
        "‘checagem’ é uma estimativa baseada em ações detectadas na Wikipédia. "
        "Os estados podem mudar durante as 48 horas de acompanhamento; "
        "alertas de alto risco permanecem disponíveis por 7 dias."
    )


def daily_detection_report_scheduler():
    print(
        "✅ Relatório diário agendado para "
        "20:05 (horário de Brasília)."
    )

    tz = ZoneInfo(
        REPORT_TIMEZONE
    )

    while True:
        try:
            cleanup_detection_stats()
            cleanup_community_stats()

            now = datetime.now(tz)

            report_end = now.replace(
                hour=DAILY_REPORT_HOUR,
                minute=DAILY_REPORT_MINUTE,
                second=0,
                microsecond=0
            )

            report_date = report_end.date().isoformat()

            with detection_stats_lock:
                last_report_date = (
                    detection_stats.get(
                        "last_report_date"
                    )
                )

            if (
                now >= report_end
                and
                last_report_date
                !=
                report_date
            ):
                end_timestamp = (
                    report_end.timestamp()
                )

                start_timestamp = (
                    report_end
                    -
                    timedelta(hours=24)
                ).timestamp()

                message = (
                    build_daily_detection_report(
                        start_timestamp,
                        end_timestamp
                    )
                )

                sent = send_telegram_message(
                    message
                )

                if sent:
                    with detection_stats_lock:
                        detection_stats[
                            "last_report_date"
                        ] = report_date

                    save_detection_stats()

                    print(
                        "📊 Relatório diário publicado:",
                        report_date
                    )

                    try:
                        daily_title, monthly_title = (
                            build_wiki_daily_and_monthly_previews(now)
                        )
                        print(
                            "📝 Prévia wiki atualizada:",
                            daily_title,
                            "|",
                            monthly_title,
                        )
                    except Exception as e:
                        print(
                            "⚠️ Erro ao gerar prévia wiki:",
                            safe_exception(e)
                        )
                else:
                    print(
                        "⚠️ Falha ao publicar relatório diário."
                    )

        except Exception as e:
            print(
                "⚠️ Erro no relatório diário:",
                safe_exception(e)
            )

        time.sleep(30)


# =========================================================
# EDIÇÕES PUBLICADAS / STATUS POSTERIOR
# =========================================================

def _read_posted_edits_file(path):
    try:
        if not os.path.exists(path):
            return None, "missing"
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        return (data, None) if isinstance(data, list) else (None, "not_list")
    except Exception as exc:
        return None, safe_exception(exc)


def save_posted_edits():
    with posted_edits_persist_lock:
        with posted_edits_lock:
            data = list(posted_edits.values())
        try:
            previous, error = _read_posted_edits_file(POSTED_EDITS_FILE)
            if error is None:
                atomic_write_json(POSTED_EDITS_BACKUP_FILE, previous)
        except Exception as exc:
            print("⚠️ Backup de posted_edits não atualizado:", safe_exception(exc))
        atomic_write_json(POSTED_EDITS_FILE, data)


def high_risk_false_positive_deadline(record):
    """Retorna o fim da janela de sete dias a partir do registro do alerta."""
    if not isinstance(record, dict):
        return 0.0

    for field in ("posted_at", "detected_at", "revision_timestamp"):
        value = record.get(field)
        try:
            if isinstance(value, str) and value.strip():
                timestamp = datetime.fromisoformat(
                    value.strip().replace("Z", "+00:00")
                ).timestamp()
            else:
                timestamp = float(value)
            if timestamp > 0:
                return timestamp + HIGH_RISK_FALSE_POSITIVE_WINDOW_SECONDS
        except (TypeError, ValueError, OverflowError):
            continue
    return 0.0


class HighRiskFalsePositiveExpired(RuntimeError):
    pass


def high_risk_false_positive_is_available(record, now=None):
    deadline = high_risk_false_positive_deadline(record)
    if deadline <= 0:
        return False
    return float(time.time() if now is None else now) < deadline


def is_verified_high_risk_record(revision_id, record=None):
    """Identifica somente itens que passaram pelo gate persistente de alto risco."""
    if isinstance(record, dict) and record.get("ptwiki_delay_verified") is True:
        return True
    archive = globals().get("high_risk_archive")
    if not isinstance(archive, dict):
        return False
    archived = archive.get(str(revision_id))
    return (
        isinstance(archived, dict)
        and archived.get("ptwiki_delay_verified") is True
    )


def posted_edit_retention_seconds(revision_id, record):
    if is_verified_high_risk_record(revision_id, record):
        return HIGH_RISK_FALSE_POSITIVE_WINDOW_SECONDS
    return POSTED_EDIT_TRACK_SECONDS


def posted_edit_is_within_retention(revision_id, record, now=None):
    try:
        age = float(time.time() if now is None else now) - float(
            record.get("posted_at", 0)
        )
    except (TypeError, ValueError, OverflowError, AttributeError):
        return False
    return age <= posted_edit_retention_seconds(revision_id, record)


def _restore_active_high_risk_post_records(target, now=None):
    """Recupera do arquivo de alto risco metadados já removidos após 48h.

    O arquivo recebe uma cópia completa do registro quando o candidato é
    aprovado. Assim, uma implantação desta versão também corrige cards que já
    ultrapassaram a retenção antiga, desde que ainda estejam dentro dos 7 dias.
    """
    if not isinstance(target, dict):
        return 0
    current_time = float(time.time() if now is None else now)
    archive = globals().get("high_risk_archive")
    if not isinstance(archive, dict):
        return 0

    recovered = 0
    for key, archived in list(archive.items()):
        key = str(key)
        if key in target or not isinstance(archived, dict):
            continue
        if archived.get("ptwiki_delay_verified") is not True:
            continue
        if not high_risk_false_positive_is_available(archived, now=current_time):
            continue
        try:
            revision_id = int(archived.get("revision_id") or key)
            message_id = int(archived.get("message_id"))
            posted_at = float(archived.get("posted_at"))
        except (TypeError, ValueError, OverflowError):
            continue
        if not archived.get("base_message"):
            continue
        target[key] = {
            **archived,
            "revision_id": revision_id,
            "message_id": message_id,
            "posted_at": posted_at,
        }
        recovered += 1
    return recovered


def cleanup_posted_edits(save=True):
    now = time.time()
    removed = False
    expired_high_risk_pending = []

    with posted_edits_lock:
        expired = [
            key
            for key, item in posted_edits.items()
            if not posted_edit_is_within_retention(key, item, now=now)
        ]

        for key in expired:
            item = posted_edits[key]
            if (
                not item.get("status")
                and is_verified_high_risk_record(key, item)
            ):
                expired_high_risk_pending.append(dict(item))
            del posted_edits[key]
            removed = True

    # O backend já rejeita o clique vencido. Esta tentativa adicional remove
    # visualmente Resolver/Falso + do post sem bloquear a limpeza se o Telegram
    # estiver indisponível.
    for item in expired_high_risk_pending:
        try:
            revision_id = int(item.get("revision_id"))
            edit_telegram_reply_markup(
                item.get("message_id"),
                reply_markup_without_resolution_buttons(
                    item.get("reply_markup"), revision_id
                ),
            )
        except Exception as exc:
            print(
                "⚠️ Não foi possível remover botões vencidos do alerta de alto risco:",
                safe_exception(exc),
            )

    if removed and save:
        try:
            save_posted_edits()
        except Exception as e:
            print(
                "⚠️ Erro ao limpar posted_edits:",
                safe_exception(e)
            )


def load_posted_edits():
    global posted_edits
    now = time.time()
    sources = []
    for name, path in (("principal", POSTED_EDITS_FILE), ("backup", POSTED_EDITS_BACKUP_FILE)):
        data, error = _read_posted_edits_file(path)
        if data is not None:
            sources.append((name, data))
        elif error != "missing":
            print("⚠️ posted_edits", name, "ilegível:", error)

    if not sources:
        loaded = {}
        recovered = _restore_active_high_risk_post_records(loaded, now=now)
        with posted_edits_lock:
            posted_edits = loaded
        if recovered:
            print(
                "✅ Posts de alto risco recuperados do arquivo persistente:",
                recovered,
            )
            return True
        print("⚠️ Nenhum estado posted_edits disponível; startup não sobrescreverá os arquivos.")
        return False

    choices = []
    for name, data in sources:
        loaded, reasons = {}, {}
        for item in data:
            if not isinstance(item, dict):
                reasons["not_dict"] = reasons.get("not_dict", 0) + 1
                continue
            try:
                revision_id = int(item.get("revision_id"))
                message_id = int(item.get("message_id"))
                posted_at = float(item.get("posted_at"))
            except Exception:
                reasons["invalid_fields"] = reasons.get("invalid_fields", 0) + 1
                continue
            if not posted_edit_is_within_retention(
                revision_id, item, now=now
            ):
                reasons["expired"] = reasons.get("expired", 0) + 1
                continue
            if not item.get("base_message"):
                reasons["missing_base_message"] = reasons.get("missing_base_message", 0) + 1
                continue
            loaded[str(revision_id)] = {**item, "revision_id": revision_id,
                                        "message_id": message_id, "posted_at": posted_at}
        choices.append((len(loaded), name, loaded, len(data), reasons))

    _, source_name, loaded, raw_count, reasons = max(choices, key=lambda x: x[0])
    recovered = _restore_active_high_risk_post_records(loaded, now=now)
    with posted_edits_lock:
        posted_edits = loaded
    print(
        f"✅ Edições publicadas restauradas: {len(loaded)} | origem={source_name} "
        f"| registros={raw_count} | recuperados_alto_risco={recovered} "
        f"| descartados={max(0, raw_count + recovered-len(loaded))} | motivos={reasons}"
    )
    # Não chama save_posted_edits(): deploy/startup nunca consolida restauração parcial.
    if raw_count and not loaded:
        print("🛡️ Proteção ativa: restauração vazia não será persistida sobre o estado existente.")
    return True



def register_posted_edit(item, telegram_message):
    try:
        revision_id = int(
            item.get("revision_id")
        )

        message_id = int(
            telegram_message.get("message_id")
        )

    except Exception:
        return

    posted_at = time.time()

    # stats_payload pode existir explicitamente como None em alguns tipos de
    # alerta (por exemplo, observação/vigilância). Nunca chamar .get() nele
    # sem normalização: a mensagem já pode ter sido enviada ao Telegram e o
    # registro em posted_edits não pode falhar depois do envio.
    stats_payload = item.get("stats_payload")
    if not isinstance(stats_payload, dict):
        stats_payload = {}

    record = {
        "revision_id": revision_id,
        "rcid": item.get("rcid"),
        "title": item.get("page_title"),
        "username": item.get("username"),
        "edit_comment": item.get("edit_comment"),
        "revision_timestamp": item.get("revision_timestamp"),
        "diff_url": item.get("diff_url"),
        "revert_risk": stats_payload.get("revert_risk"),
        "cope_b": stats_payload.get("cope_b"),
        "prior_history": stats_payload.get("prior_history"),
        "is_new_page": bool(stats_payload.get("is_new_page")),
        "new_page_legitimacy": stats_payload.get("new_page_legitimacy"),
        "raw_score": stats_payload.get("raw_score"),
        "diff_added": stats_payload.get("diff_added", ""),
        "diff_removed": stats_payload.get("diff_removed", ""),
        "risk_reasons": stats_payload.get("risk_reasons", ""),
        "byte_delta": stats_payload.get("byte_delta"),
        "final_score": stats_payload.get("score"),
        "message_id": message_id,
        "base_message": item.get("message", ""),
        "parse_mode": item.get("parse_mode"),
        "reply_markup": item.get("reply_markup"),
        "alert_kind": item.get("alert_kind", "normal"),
        "abuse_filter_test_case_id": item.get("abuse_filter_test_case_id"),
        "abuse_filter_test_trigger": bool(item.get("abuse_filter_test_trigger")),
        "posted_at": posted_at,
        "status": None,
    }

    with posted_edits_lock:
        posted_edits[
            str(revision_id)
        ] = record

    try:
        save_posted_edits()
        print(
            "💾 Revisão registrada para acompanhamento:",
            revision_id,
            "→ Telegram",
            message_id
        )

        record_community_event(
            "alert",
            actor=None,
            title=item.get("page_title"),
            timestamp=posted_at,
            revision_id=revision_id,
            metadata={
                "alert_kind": item.get("alert_kind", "normal"),
                "telegram_message_id": message_id,
            },
        )

    except Exception as e:
        print(
            "⚠️ Erro ao persistir revisão publicada:",
            safe_exception(e)
        )

    if stats_payload:
        register_detection_stat(
            revision_id=revision_id,
            title=item.get("page_title"),
            posted_at=posted_at,
            score=stats_payload.get("score"),
            revert_risk=stats_payload.get(
                "revert_risk"
            ),
        )


def get_revision_tags(revision_id):
    try:
        response = requests.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "prop": "revisions",
                "revids": int(revision_id),
                "rvprop": "ids|tags",
            },
            headers=HEADERS,
            timeout=20
        )

        response.raise_for_status()
        data = response.json()

        if data.get("error"):
            return set()

        pages = (
            data
            .get("query", {})
            .get("pages", [])
        )

        for page in pages:
            revisions = page.get(
                "revisions",
                []
            )

            for revision in revisions:
                if (
                    int(
                        revision.get(
                            "revid",
                            0
                        )
                    )
                    ==
                    int(revision_id)
                ):
                    return set(
                        revision.get(
                            "tags",
                            []
                        )
                    )

    except Exception as e:
        print(
            "⚠️ Erro ao consultar tags da revisão",
            revision_id,
            ":",
            safe_exception(e)
        )

    return set()


def test_patrol_visibility_access():
    """
    Testa diretamente se a sessão autenticada consegue pedir
    rcprop=patrolled no RecentChanges.

    Esta chamada diagnóstica também conta para o intervalo de patrulhamento:
    após executá-la, o próximo lote normal só poderá ocorrer 50s depois.
    """

    global patrol_api_test_ok
    global patrol_api_test_code
    global patrol_api_test_info
    global patrol_visibility_supported
    global last_patrol_request_at

    try:
        # Reserva o ciclo antes da chamada. Assim o teste de inicialização
        # não permite uma segunda chamada antes do intervalo configurado.
        with patrol_request_lock:
            last_patrol_request_at = time.monotonic()

        response = wikimedia_session.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "recentchanges",
                "rctype": "edit|new",
                "rcprop": "ids|patrolled|timestamp",
                "rclimit": 1,
                "rcdir": "older",
            },
            timeout=25
        )
        response.raise_for_status()
        data = response.json()
        error = data.get("error")

        if error:
            patrol_api_test_ok = False
            patrol_api_test_code = str(
                error.get("code") or "erro_desconhecido"
            )
            patrol_api_test_info = str(
                error.get("info") or "sem detalhes"
            )
            patrol_visibility_supported = False

            print(
                "❌ Teste rcprop=patrolled falhou:",
                patrol_api_test_code,
                "-",
                patrol_api_test_info
            )
            return False

        patrol_api_test_ok = True
        patrol_api_test_code = "ok"
        patrol_api_test_info = "rcprop=patrolled aceito pela API"
        patrol_visibility_supported = True

        print(
            "✅ Teste rcprop=patrolled: API permitiu a leitura."
        )
        return True

    except Exception as e:
        patrol_api_test_ok = False
        patrol_api_test_code = "exception"
        patrol_api_test_info = str(e)
        patrol_visibility_supported = False
        print(
            "❌ Exceção no teste rcprop=patrolled:",
            safe_exception(e)
        )
        return False


def wikimedia_login():
    """
    Autentica uma sessão persistente usando Bot Password.

    Depois do login:
    1. consulta os direitos efetivos da sessão;
    2. registra patrol, patrolmarks e autopatrol individualmente;
    3. testa de fato rcprop=patrolled no RecentChanges.

    O teste real da API é a fonte final para definir se a leitura de
    patrulhamento está disponível. Isso evita falsos negativos causados
    apenas pela interpretação da lista de direitos.
    """

    global wikimedia_authenticated
    global wikimedia_authenticated_user
    global wikimedia_auth_error
    global wikimedia_rights
    global wikimedia_groups
    global patrol_visibility_supported
    global patrol_api_test_ok
    global patrol_api_test_code
    global patrol_api_test_info

    patrol_api_test_ok = None
    patrol_api_test_code = None
    patrol_api_test_info = None

    if not WIKIMEDIA_BOT_USERNAME or not WIKIMEDIA_BOT_PASSWORD:
        wikimedia_authenticated = False
        wikimedia_authenticated_user = None
        wikimedia_rights = set()
        wikimedia_groups = set()
        wikimedia_auth_error = (
            "credenciais Wikimedia não configuradas"
        )
        patrol_visibility_supported = False
        print(
            "⚠️ WIKIMEDIA_BOT_USERNAME/WIKIMEDIA_BOT_PASSWORD "
            "não configurados."
        )
        return False

    with wikimedia_auth_lock:
        try:
            # Uma sessão BotPassword já autenticada não aceita novo action=login.
            existing_response = wikimedia_session.get(
                WIKIPEDIA_API,
                params={
                    "action": "query", "meta": "userinfo",
                    "format": "json", "formatversion": 2,
                },
                timeout=25,
            )
            existing_response.raise_for_status()
            existing_data = existing_response.json()
            if existing_data.get("error"):
                raise RuntimeError(f"userinfo Wikimedia: {existing_data['error']}")
            existing_user = existing_data.get("query", {}).get("userinfo", {})
            expected_user = WIKIMEDIA_BOT_USERNAME.split("@", 1)[0]
            existing_name = existing_user.get("name")
            if existing_name and not existing_user.get("anon") and existing_user.get("id", 0):
                if existing_name != expected_user:
                    raise RuntimeError("Sessão Wikimedia pertence a outra conta")
                print("✅ Sessão BotPassword já autenticada; reutilizando.")
            else:
                token_response = wikimedia_session.get(
                    WIKIPEDIA_API,
                    params={
                        "action": "query",
                        "meta": "tokens",
                        "type": "login",
                        "format": "json",
                        "formatversion": 2,
                    },
                    timeout=25
                )
                token_response.raise_for_status()
                token_data = token_response.json()
                login_token = (
                    token_data
                    .get("query", {})
                    .get("tokens", {})
                    .get("logintoken")
                )

                if not login_token:
                    raise RuntimeError(
                        "token de login não retornado"
                    )

                login_response = wikimedia_session.post(
                    WIKIPEDIA_API,
                    data={
                        "action": "login",
                        "lgname": WIKIMEDIA_BOT_USERNAME,
                        "lgpassword": WIKIMEDIA_BOT_PASSWORD,
                        "lgtoken": login_token,
                        "format": "json",
                        "formatversion": 2,
                    },
                    timeout=25
                )
                login_response.raise_for_status()
                login_data = login_response.json()

                login_result = (
                    login_data
                    .get("login", {})
                    .get("result")
                )

                if login_result != "Success":
                    reason = (
                        login_data
                        .get("login", {})
                        .get("reason")
                        or
                        login_result
                        or
                        "falha desconhecida"
                    )
                    raise RuntimeError(
                        f"login Wikimedia falhou: {reason}"
                    )

            user_response = wikimedia_session.get(
                WIKIPEDIA_API,
                params={
                    "action": "query",
                    "meta": "userinfo",
                    "uiprop": "rights|groups",
                    "format": "json",
                    "formatversion": 2,
                },
                timeout=25
            )
            user_response.raise_for_status()
            user_data = user_response.json()
            userinfo = (
                user_data
                .get("query", {})
                .get("userinfo", {})
            )

            wikimedia_authenticated_user = userinfo.get("name")
            if wikimedia_authenticated_user != expected_user:
                raise RuntimeError("Identidade Wikimedia diferente da conta configurada")
            wikimedia_rights = set(
                userinfo.get("rights", [])
            )
            wikimedia_groups = set(
                userinfo.get("groups", [])
            )
            wikimedia_authenticated = not bool(
                userinfo.get("anon")
            )

            if not wikimedia_authenticated:
                raise RuntimeError(
                    "sessão permaneceu anônima após login"
                )

            print(
                "✅ Wikimedia autenticada como:",
                wikimedia_authenticated_user
            )
            print(
                "🔎 Direitos efetivos da sessão:"
            )
            print(
                "   patrol =",
                "sim" if "patrol" in wikimedia_rights else "não"
            )
            print(
                "   patrolmarks =",
                "sim" if "patrolmarks" in wikimedia_rights else "não"
            )
            print(
                "   autopatrol =",
                "sim" if "autopatrol" in wikimedia_rights else "não"
            )
            print(
                "   grupo confirmed =",
                "sim" if "confirmed" in wikimedia_groups else "não"
            )
            for right in (
                "abusefilter-view",
                "abusefilter-view-private",
                "abusefilter-log",
                "abusefilter-log-detail",
                "abusefilter-log-private",
                "abusefilter-access-protected-vars",
                "abusefilter-protected-vars-log",
            ):
                print(
                    f"   {right} =",
                    "sim" if right in wikimedia_rights else "não"
                )

            # O teste prático é deliberadamente executado mesmo se a lista
            # de rights não contiver patrol/patrolmarks. A resposta real do
            # RecentChanges é a fonte definitiva para o bot.
            test_ok = test_patrol_visibility_access()

            if test_ok:
                wikimedia_auth_error = None
                print(
                    "✅ Direito de leitura de patrulhamento disponível."
                )
            else:
                wikimedia_auth_error = (
                    "rcprop=patrolled recusado: "
                    f"{patrol_api_test_code}: {patrol_api_test_info}"
                )

            return True

        except Exception as e:
            wikimedia_authenticated = False
            wikimedia_authenticated_user = None
            wikimedia_rights = set()
            wikimedia_groups = set()
            patrol_visibility_supported = False
            wikimedia_auth_error = str(e)
            patrol_api_test_ok = False
            patrol_api_test_code = "login_error"
            patrol_api_test_info = str(e)
            print(
                "❌ Falha no login Wikimedia:",
                safe_exception(e)
            )
            return False

def get_revision_tags_batch(revision_ids):
    """
    Consulta tags de várias revisões em uma única chamada.
    O lote é limitado a REVISION_TAG_BATCH_SIZE para manter a
    requisição pequena e previsível.
    """

    ids = []

    for revision_id in revision_ids:
        try:
            value = int(revision_id)
        except Exception:
            continue

        if value not in ids:
            ids.append(value)

        if len(ids) >= REVISION_TAG_BATCH_SIZE:
            break

    if not ids:
        return {}

    try:
        response = wikimedia_session.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "prop": "revisions",
                "revids": "|".join(
                    str(value)
                    for value in ids
                ),
                "rvprop": "ids|tags",
            },
            timeout=25
        )
        response.raise_for_status()
        data = response.json()

        if data.get("error"):
            return {}
        result = {}

        for page in (
            data
            .get("query", {})
            .get("pages", [])
        ):
            for revision in page.get("revisions", []):
                try:
                    revid = int(
                        revision.get("revid")
                    )
                except Exception:
                    continue

                result[revid] = set(
                    revision.get("tags", [])
                )

        return result

    except Exception as e:
        print(
            "⚠️ Erro na consulta em lote de tags:",
            safe_exception(e)
        )
        return {}


def get_patrol_status_batch(records):
    """
    Faz no máximo uma solicitação de patrulhamento a cada 30 segundos.

    A chamada busca até 500 mudanças recentes de uma vez e compara
    localmente os revids/rcids com as mensagens acompanhadas.
    Isso evita uma requisição por edição.
    """

    global last_patrol_request_at
    global patrol_visibility_supported
    global patrol_visibility_warning_printed

    if not wikimedia_authenticated:
        return {}

    if patrol_visibility_supported is not True:
        return {}

    now = time.monotonic()

    with patrol_request_lock:
        elapsed = now - last_patrol_request_at

        if elapsed < PATROL_REQUEST_INTERVAL_SECONDS:
            return {}

        # Reserva o ciclo antes da chamada para impedir que duas
        # threads disparem requisições simultâneas por acidente.
        last_patrol_request_at = now

    try:
        response = wikimedia_session.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "recentchanges",
                "rctype": "edit|new",
                "rcprop": "ids|patrolled|timestamp",
                "rclimit": PATROL_RECENTCHANGES_LIMIT,
                "rcdir": "older",
            },
            timeout=25
        )

        if response.status_code in (401, 403):
            print(
                "⚠️ Sessão Wikimedia perdeu autenticação; tentando novo login."
            )
            if wikimedia_login():
                patrol_visibility_warning_printed = False
            return {}

        response.raise_for_status()
        data = response.json()

        error = data.get("error")

        if error:
            code = error.get("code", "")
            info = error.get("info", "")

            if code == "rcpermissiondenied":
                print(
                    "⚠️ rcprop=patrolled recusado; tentando renovar a sessão Wikimedia."
                )
                if wikimedia_login():
                    patrol_visibility_warning_printed = False
                    return {}
                patrol_visibility_supported = False

            if not patrol_visibility_warning_printed:
                patrol_visibility_warning_printed = True
                print(
                    "⚠️ Falha ao ler patrulhamento:",
                    code,
                    info
                )

            return {}

        changes = (
            data
            .get("query", {})
            .get("recentchanges", [])
        )

        tracked_ids = {
            int(record["revision_id"])
            for record in records
            if record.get("revision_id") is not None
        }

        result = {}

        for change in changes:
            try:
                revid = int(
                    change.get("revid", 0)
                )
            except Exception:
                continue

            if revid not in tracked_ids:
                continue

            result[revid] = (
                "patrolled" in change
                and
                change.get("patrolled") is not False
            )

        return result

    except Exception as e:
        print(
            "⚠️ Erro na consulta em lote de patrulhamento:",
            safe_exception(e)
        )
        return {}


def verify_direct_undo(title, revision_id):
    """Confirm adjacent undo by content hashes, even when mw-reverted is delayed.

    Returns the actual reverting username only if the immediate next revision
    has an undo/revert tag AND restores the SHA1 of the revision preceding the
    alerted edit. No guess based solely on a generic revert tag.
    """
    try:
        response = requests.get(WIKIPEDIA_API, params={
            "action": "query", "format": "json", "formatversion": 2,
            "prop": "revisions", "titles": title,
            "rvprop": "ids|sha1|user|tags", "rvdir": "older",
            "rvstartid": int(revision_id), "rvlimit": 2,
        }, headers=HEADERS, timeout=20)
        response.raise_for_status()
        pages = response.json().get("query", {}).get("pages", [])
        before = pages[0].get("revisions", []) if pages else []
        if len(before) < 2 or int(before[0].get("revid", -1)) != int(revision_id):
            return None
        previous_hash = before[1].get("sha1")
        if not previous_hash:
            return None
        response = requests.get(WIKIPEDIA_API, params={
            "action": "query", "format": "json", "formatversion": 2,
            "prop": "revisions", "titles": title,
            "rvprop": "ids|sha1|user|tags", "rvdir": "newer",
            "rvstartid": int(revision_id), "rvlimit": 2,
        }, headers=HEADERS, timeout=20)
        response.raise_for_status()
        pages = response.json().get("query", {}).get("pages", [])
        after = pages[0].get("revisions", []) if pages else []
        if len(after) < 2 or int(after[0].get("revid", -1)) != int(revision_id):
            return None
        undo = after[1]
        if not ({"mw-undo", "mw-rollback", "mw-manual-revert"} & set(undo.get("tags") or [])):
            return None
        if undo.get("sha1") != previous_hash:
            return None
        return undo.get("user") or None
    except Exception as exc:
        print("⚠️ Falha ao confirmar desfazer direto:", safe_exception(exc))
        return None


def get_reverter_username(title, revision_id):
    """Tenta identificar quem realizou a reversão sem presumir um nome.

    Procura revisões posteriores próximas e usa sinais explícitos do MediaWiki
    (tags de rollback/undo e comentários de reversão). Se não houver evidência
    suficiente, retorna None. Esta consulta só ocorre depois de a revisão já
    ter sido confirmada como revertida.
    """
    try:
        response = requests.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "prop": "revisions",
                "titles": title,
                "rvprop": "ids|user|comment|tags|timestamp",
                "rvdir": "newer",
                "rvstartid": int(revision_id),
                "rvlimit": 20,
            },
            headers=HEADERS,
            timeout=20,
        )
        response.raise_for_status()
        data = response.json()
        if data.get("error"):
            return None

        pages = data.get("query", {}).get("pages", [])
        for page in pages:
            revisions = page.get("revisions", [])
            for rev in revisions:
                try:
                    rid = int(rev.get("revid"))
                except Exception:
                    continue
                if rid == int(revision_id):
                    continue

                # MediaWiki pode devolver tanto tags internas (mw-*) quanto
                # nomes/variações localizadas. Normalizamos para reconhecer
                # também reversões manuais, que são comuns em autorreversões.
                tags = {
                    str(tag).strip().casefold()
                    for tag in (rev.get("tags") or [])
                }
                comment = (rev.get("comment") or "").casefold()

                explicit_tag = bool(tags.intersection({
                    "mw-rollback",
                    "mw-undo",
                    "mw-manual-revert",
                    "manual revert",
                    "reversão manual",
                    "reversao manual",
                })) or any(
                    ("manual" in tag and ("revert" in tag or "revers" in tag))
                    for tag in tags
                )

                explicit_comment = any(x in comment for x in (
                    "reverteu", "revertida", "revertido", "desfeita",
                    "desfeito", "desfazer", "rollback",
                    "reversão manual", "reversao manual",
                ))

                if explicit_tag or explicit_comment:
                    # Retorna o autor da revisão que efetivamente realizou a
                    # reversão. O monitor já compara este nome ao autor da
                    # revisão alertada; se forem iguais, registra self_reverted.
                    return rev.get("user") or None
    except Exception as e:
        print("⚠️ Não foi possível identificar quem reverteu:", safe_exception(e))
    return None


def observation_remaining_line(username):
    observation = get_observation(username)
    if not observation:
        return ""

    try:
        remaining = float(observation.get("expires_at") or 0) - time.time()
    except Exception:
        return ""

    if remaining <= 0:
        return ""

    return f"\n⏳ Tempo restante de observação: {format_remaining(remaining)}"


def message_with_status(record, status, reverter=None, deleter=None, patroller=None):
    title = article_link_html(record.get("title") or "Sem título")
    username = user_contributions_link_html(record.get("username") or "Desconhecido")
    comment = html.escape(str(record.get("edit_comment") or "Sem resumo"))
    risk = record.get("revert_risk")
    diff_url = record.get("diff_url") or ""

    assessment = telegram_assessment_html(
        risk, record.get("cope_b"), prior_history=record.get("prior_history")
    )
    risk_line = f"\n{assessment}\n" if assessment else ""

    edit_link = edit_link_html(diff_url)

    if status == "self_reverted":
        return (
            "↩️ Edição autorrevertida\n\n"
            f"📝 {title}\n"
            f"👤 {username}\n"
            f"💬 {comment}\n"
            f"{risk_line}\n"
            f"{edit_link}"
        )

    if status == "reverted":
        reverter_line = (
            f"\nRevertido por: {html.escape(str(reverter))}" if reverter else ""
        )

        if record.get("alert_kind") in (
            "observed",
            "abuse_filter_test",
            "abuse_filter_test_observed",
        ):
            remaining_line = observation_remaining_line(
                record.get("username") or ""
            )
            return (
                "↩️ Edição de conta observada revertida\n\n"
                f"📝 {title}\n"
                f"👤 {username}\n"
                f"💬 {comment}\n"
                f"{risk_line}\n"
                f"{edit_link}"
                f"{reverter_line}"
                f"{remaining_line}"
            )

        return (
            "↩️ Possível edição incorreta revertida\n\n"
            f"📝 {title}\n"
            f"👤 {username}\n"
            f"💬 {comment}\n"
            f"{risk_line}\n"
            f"{edit_link}"
            f"{reverter_line}"
        )

    if status == "patrolled":
        patroller_line = (
            f"\nPatrulhada por: {user_contributions_link_html(patroller)}"
            if patroller else ""
        )
        return (
            "✅ Possível edição incorreta patrulhada\n\n"
            f"📝 {title}\n"
            f"👤 {username}\n"
            f"💬 {comment}\n"
            f"{risk_line}\n"
            f"{edit_link}"
            f"{patroller_line}"
        )

    if status == "false_positive":
        false_item = {
            "title": record.get("title"),
            "username": record.get("username"),
            "edit_comment": record.get("edit_comment"),
            "diff_url": record.get("diff_url"),
            "revert_risk": record.get("revert_risk"),
            "cope_b": record.get("cope_b"),
            "prior_history": record.get("prior_history"),
            "marked_by": record.get("false_positive_by"),
        }
        return false_positive_message(false_item, fixed=False)

    if status == "resolved_no_action":
        resolver = record.get("resolved_by")
        resolver_line = (
            f"\nVisto por: {html.escape(str(resolver))}"
            if resolver
            else ""
        )
        return (
            "✅ Edição vista — nenhuma ação necessária\n\n"
            f"📝 {title}\n"
            f"👤 {username}\n"
            f"💬 {comment}\n"
            f"{risk_line}\n"
            f"{edit_link}"
            f"{resolver_line}"
        )

    if status == "deleted":
        deleter_line = (
            f"\nEliminada por: {html.escape(str(deleter))}" if deleter else ""
        )
        return (
            "🗑️ Página eliminada após alerta de possível edição incorreta\n\n"
            f"📝 {title}\n"
            f"👤 {username}\n"
            f"💬 {comment}\n"
            f"{risk_line}\n"
            f"{edit_link}"
            f"{deleter_line}"
        )

    return record.get("base_message", "").rstrip()


# Estado da entrega visual é independente da resolução lógica da revisão.
# Só avisos marcados explicitamente após esta versão entram na recuperação.
TELEGRAM_STATUS_RETRY_LIMIT = 8
TELEGRAM_STATUS_RETRY_DELAYS = (15, 60, 180, 600, 1800, 3600, 3600, 3600)
TERMINAL_ALERT_STATUSES = ("reverted", "self_reverted", "patrolled", "deleted")


def record_status_delivery(revision_id, success):
    """Persiste o resultado sem recolocar uma revisão resolvida nas pendências."""
    with posted_edits_lock:
        live = posted_edits.get(str(revision_id))
        if not live:
            return
        if success:
            live.pop("status_telegram_retry", None)
        elif live.get("status") in TERMINAL_ALERT_STATUSES:
            live["status_telegram_retry"] = {
                "attempts": 1,
                "next_at": time.time() + TELEGRAM_STATUS_RETRY_DELAYS[0],
                "status": live["status"],
            }
    save_posted_edits()


def retry_failed_status_messages():
    """Reconstitui texto/teclado do estado salvo; não consulta nem edita a wiki."""
    now = time.time()
    with posted_edits_lock:
        due = [dict(item) for item in posted_edits.values()
               if isinstance(item.get("status_telegram_retry"), dict)
               and float(item["status_telegram_retry"].get("next_at", float("inf"))) <= now]
    for item in due[:5]:
        revision_id = str(item.get("revision_id"))
        with posted_edits_lock:
            live = posted_edits.get(revision_id)
            if not live:
                continue
            retry = live.get("status_telegram_retry")
            if not isinstance(retry, dict) or retry.get("status") != live.get("status"):
                live.pop("status_telegram_retry", None)
                continue
            attempts = int(retry.get("attempts", 1))
            if attempts >= TELEGRAM_STATUS_RETRY_LIMIT:
                print("⚠️ Atualização visual esgotou tentativas:", revision_id)
                live.pop("status_telegram_retry", None)
                continue
            current = dict(live)
        status = current["status"]
        text = message_with_status(current, status,
                                   reverter=current.get("reverted_by"),
                                   deleter=current.get("deleted_by"))
        markup = tracked_edit_reply_markup(
            int(revision_id), current.get("alert_kind", "normal"),
            include_resolution_buttons=False)
        if status in ("reverted", "self_reverted"):
            reversal_diagnostic("telegram_recuperacao_iniciada", revision_id, tentativa=attempts)
        retry_started = time.monotonic()
        success = edit_telegram_message(current["message_id"], text,
                                        parse_mode="HTML", reply_markup=markup)
        if status in ("reverted", "self_reverted"):
            reversal_diagnostic("telegram_recuperacao_concluida", revision_id,
                                sucesso=success, duracao_s=round(time.monotonic() - retry_started, 3))
        with posted_edits_lock:
            live = posted_edits.get(revision_id)
            if not live or not isinstance(live.get("status_telegram_retry"), dict):
                continue
            if live.get("status") != status:
                live.pop("status_telegram_retry", None)
            elif success:
                live.pop("status_telegram_retry", None)
                print("✅ Aviso atualizado após nova tentativa:", revision_id)
            else:
                next_attempts = attempts + 1
                if next_attempts >= TELEGRAM_STATUS_RETRY_LIMIT:
                    live.pop("status_telegram_retry", None)
                    print("⚠️ Atualização visual esgotou tentativas:", revision_id)
                else:
                    live["status_telegram_retry"] = {
                        "attempts": next_attempts,
                        "next_at": time.time() + TELEGRAM_STATUS_RETRY_DELAYS[
                            min(next_attempts - 1, len(TELEGRAM_STATUS_RETRY_DELAYS) - 1)],
                        "status": status,
                    }
        save_posted_edits()


REVERSAL_LOG_SUMMARY_INTERVAL_SECONDS = 900
_reversal_log_counters = {"consultas": 0, "reversoes": 0, "telegram_sucesso": 0, "telegram_falha": 0, "erros": 0}
_reversal_log_lock = threading.Lock()
_reversal_log_last_summary = time.monotonic()
_direct_undo_last_checked = {}
_direct_undo_check_lock = threading.Lock()


def reversal_diagnostic(stage, revision_id=None, **details):
    """Record operational outcomes, not every normal poll; never log Telegram identities."""
    global _reversal_log_last_summary
    quiet = {"ciclo_iniciado", "consulta_tags_iniciada", "consulta_tags_concluida",
             "reversao_identificada",
             "telegram_edicao_iniciada", "telegram_recuperacao_iniciada"}
    with _reversal_log_lock:
        if stage == "consulta_tags_concluida":
            _reversal_log_counters["consultas"] += 1
        elif stage == "reversao_confirmada":
            _reversal_log_counters["reversoes"] += 1
        elif stage in ("telegram_edicao_concluida", "telegram_recuperacao_concluida"):
            key = "telegram_sucesso" if details.get("sucesso") else "telegram_falha"
            _reversal_log_counters[key] += 1
        elif "erro" in stage or "falha" in stage:
            _reversal_log_counters["erros"] += 1
        now = time.monotonic()
        summary = None
        if now - _reversal_log_last_summary >= REVERSAL_LOG_SUMMARY_INTERVAL_SECONDS:
            summary = dict(_reversal_log_counters)
            for key in _reversal_log_counters:
                _reversal_log_counters[key] = 0
            _reversal_log_last_summary = now
    stamp = datetime.now(timezone.utc).isoformat(timespec="milliseconds")
    if summary is not None:
        print(f"📊 REVERSAO_RESUMO utc={stamp} periodo_s=900 "
              + " ".join(f"{key}={value}" for key, value in summary.items()), flush=True)
    if stage in quiet or (stage == "telegram_recuperacao_concluida" and details.get("sucesso")):
        return
    extra = " ".join(f"{key}={value}" for key, value in details.items())
    print(f"🔎 REVERSAO_DIAG utc={stamp} etapa={stage} revisao={revision_id or '-'} {extra}", flush=True)


def _select_direct_undo_candidates(active, tags_by_revision, now=None):
    """Prioriza etiquetas e limita a frequência do fallback de desfazer."""
    if now is None:
        now = time.monotonic()

    tagged = []
    remaining = []
    for record in active:
        revision_id = int(record["revision_id"])
        tags = tags_by_revision.get(revision_id) or []
        if set(tags) & {"mw-reverted", "revertido"}:
            tagged.append(record)
        else:
            remaining.append(record)

    candidates = set()
    with _direct_undo_check_lock:
        for revision_id, checked_at in list(_direct_undo_last_checked.items()):
            if now - checked_at >= DIRECT_UNDO_RECHECK_SECONDS:
                _direct_undo_last_checked.pop(revision_id, None)

        for record in remaining:
            revision_id = int(record["revision_id"])
            # Etiquetas de edição móvel e outras são comuns em revisões revertidas.
            # Só consulta o fallback quando a revisão foi retornada pela API.
            if revision_id not in tags_by_revision:
                continue
            last_checked = _direct_undo_last_checked.get(revision_id)
            if (
                last_checked is not None
                and now - last_checked < DIRECT_UNDO_RECHECK_SECONDS
            ):
                continue
            candidates.add(revision_id)
            _direct_undo_last_checked[revision_id] = now
            if len(candidates) >= DIRECT_UNDO_CHECKS_PER_CYCLE:
                break

    return tagged + remaining, candidates


def _process_posted_statuses(
    active,
    tags_by_revision=None,
    patrol_by_revision=None,
    direct_undo_candidates=None,
):
    """Resolve a snapshot; recheck live state under lock before committing."""
    tags_by_revision = tags_by_revision or {}
    patrol_by_revision = patrol_by_revision or {}
    direct_undo_candidates = direct_undo_candidates or set()
    changed_any = False

    for record in active:
        revision_id = int(
            record["revision_id"]
        )
        current_status = record.get("status")
        new_status = None
        reversal_source = None
        direct_undo_author = None

        tags = tags_by_revision.get(
            revision_id
        )

        if set(tags or ()) & {"mw-reverted", "revertido"}:
            new_status = "reverted"
            reversal_source = "tag"
        elif revision_id in direct_undo_candidates:
            direct_undo_author = verify_direct_undo(
                record.get("title") or "", revision_id
            )
            if direct_undo_author:
                new_status = "reverted"
                reversal_source = "desfazer_direto"

        if new_status is None and current_status != "patrolled":
            if patrol_by_revision.get(revision_id) is True:
                new_status = "patrolled"

        if (
            new_status
            and
            new_status != current_status
        ):
            test_observation_escalated = False
            if new_status == "reverted":
                reversal_diagnostic("reversao_identificada", revision_id,
                                    origem=reversal_source)
                test_case_id = record.get("abuse_filter_test_case_id")
                if test_case_id and not record.get("archive_only") and not record.get("abuse_filter_test_trigger"):
                    test_observation_escalated = escalate_abuse_filter_test_case(
                        test_case_id,
                        record.get("username") or "",
                    )
                    if test_observation_escalated:
                        record["alert_kind"] = "observed"
            reverter = None

            # Quando a revisão foi revertida, identifica primeiro o autor
            # da reversão para distinguir uma reversão comum de uma
            # autorreversão. A comparação usa a mesma normalização de nomes
            # já empregada pelo bot (espaços/underscores e casefold).
            if new_status == "reverted":
                if reversal_source == "desfazer_direto":
                    reverter = direct_undo_author
                else:
                    reverter = get_reverter_username(
                        record.get("title") or "", revision_id
                    )

                if (
                    reverter
                    and username_key(reverter)
                    == username_key(record.get("username"))
                ):
                    new_status = "self_reverted"

            if new_status in ("reverted", "self_reverted"):
                reversal_diagnostic("reversao_confirmada", revision_id,
                                    status=new_status, autor_identificado=bool(reverter))

            if record.get("archive_only"):
                if new_status in ("reverted", "self_reverted"):
                    apply_archive_reversal(revision_id, new_status, reverter, time.time())
                continue

            patroller = None
            if new_status == "patrolled":
                patroller = get_patroller_username(
                    record.get("title") or "", revision_id
                )
            new_text = message_with_status(
                record,
                new_status,
                reverter=reverter if new_status == "reverted" else None,
                patroller=patroller,
            )

            # Após um desfecho, Resolver/Falso + deixam de ser aplicáveis.
            # Mantém apenas os controles de conta/página.
            status_reply_markup = tracked_edit_reply_markup(
                revision_id,
                record.get("alert_kind", "normal"),
                include_resolution_buttons=False
            )

            # Persistir a resolução ANTES da atualização visual no Telegram.
            # Falha de edição da mensagem não pode manter o alerta pendente.
            with posted_edits_lock:
                live = posted_edits.get(str(revision_id))
                if not live or live.get("status") in (
                    "reverted", "self_reverted", "deleted",
                    "resolved_no_action", "false_positive"
                ):
                    continue
                live["status"] = new_status
                if test_observation_escalated:
                    live["alert_kind"] = "observed"
                if reverter:
                    live["reverted_by"] = reverter
                if new_status in ("reverted", "self_reverted"):
                    live["reverted_at"] = time.time()
                elif new_status == "patrolled":
                    live["patrolled_at"] = time.time()
                    if patroller:
                        live["patrolled_by"] = patroller

            # A gravação não depende do sucesso da API do Telegram.
            save_posted_edits()
            changed_any = True
            if new_status in ("reverted", "self_reverted"):
                try:
                    apply_archive_reversal(revision_id, new_status, reverter, live["reverted_at"])
                except Exception as exc:
                    print("⚠️ Falha ao atualizar arquivo após reversão:", safe_exception(exc))
                reversal_diagnostic("telegram_edicao_iniciada", revision_id)
                telegram_edit_started = time.monotonic()
            success = edit_telegram_message(
                record["message_id"],
                new_text,
                parse_mode="HTML",
                reply_markup=status_reply_markup
            )
            record_status_delivery(revision_id, success)
            if new_status in ("reverted", "self_reverted"):
                reversal_diagnostic("telegram_edicao_concluida", revision_id,
                                    sucesso=success,
                                    duracao_s=round(time.monotonic() - telegram_edit_started, 3))
            if not success:
                print("⚠️ Estado resolvido salvo; atualização visual agendada:", revision_id)

            # Contabilizar o desfecho mesmo quando a mensagem não é editável.
            if True:
                if new_status == "self_reverted":
                    # Uma autorreversão não conta como resposta da comunidade.
                    # Ela é registrada separadamente para não inflar a
                    # capacidade de checagem do canal.
                    remove_detection_stat(revision_id)
                    record_community_event(
                        "self_revert",
                        actor=record.get("username"),
                        title=record.get("title"),
                        timestamp=time.time(),
                        revision_id=revision_id,
                    )

                elif new_status == "reverted":
                    event_time = time.time()
                    mark_detection_stat_reverted(
                        revision_id,
                        event_time
                    )
                    record_community_event(
                        "revert",
                        actor=reverter,
                        title=record.get("title"),
                        timestamp=event_time,
                        revision_id=revision_id,
                        latency=max(
                            0,
                            event_time - float(record.get("posted_at", event_time))
                        ),
                        categories=get_page_categories(record.get("title")),
                    )

                elif new_status == "patrolled":
                    event_time = time.time()
                    mark_detection_stat_patrolled(
                        revision_id,
                        event_time
                    )
                    record_community_event(
                        "patrol",
                        actor=patroller,
                        title=record.get("title"),
                        timestamp=event_time,
                        revision_id=revision_id,
                        latency=max(
                            0,
                            event_time - float(
                                record.get("posted_at", event_time)
                            )
                        ),
                    )

                print(
                    "✏️ Mensagem atualizada:",
                    revision_id,
                    "→",
                    new_status
                )

            time.sleep(1)

    if changed_any:
        try:
            save_posted_edits()
        except Exception as e:
            print(
                "⚠️ Erro ao salvar status de mensagens:",
                safe_exception(e)
            )



# Consultas e processamento separados: chamadas individuais à API, retries e
# edições no Telegram não seguram o relógio de 30 segundos dos dois pollers.
# Fila de capacidade 1: resultados novos substituem um snapshot antigo ainda
# não iniciado; o worker sempre revalida o status atual antes de editar.
_reversal_results = queue.Queue(maxsize=1)
_patrol_results = queue.Queue(maxsize=1)


def _publish_latest_result(result_queue, payload):
    try:
        result_queue.put_nowait(payload)
    except queue.Full:
        try:
            result_queue.get_nowait()
            result_queue.task_done()
        except queue.Empty:
            pass
        try:
            result_queue.put_nowait(payload)
        except queue.Full:
            pass


def _reversal_result_worker():
    while True:
        active, tags = _reversal_results.get()
        try:
            ordered_active, direct_undo_candidates = (
                _select_direct_undo_candidates(active, tags)
            )
            _process_posted_statuses(
                ordered_active,
                tags_by_revision=tags,
                direct_undo_candidates=direct_undo_candidates,
            )
        except Exception as exc:
            print("⚠️ Erro ao processar reversões:", safe_exception(exc), flush=True)
        finally:
            _reversal_results.task_done()


def _patrol_result_worker():
    while True:
        active, statuses = _patrol_results.get()
        try:
            _process_posted_statuses(active, patrol_by_revision=statuses)
        except Exception as exc:
            print("⚠️ Erro ao processar patrulhamento:", safe_exception(exc), flush=True)
        finally:
            _patrol_results.task_done()


def _posted_status_maintenance():
    while True:
        try:
            cleanup_posted_edits()
            retry_failed_status_messages()
        except Exception as exc:
            print("⚠️ Manutenção de avisos:", safe_exception(exc), flush=True)
        time.sleep(30)


def recent_archive_reversal_candidates(excluded, now):
    cutoff = datetime.fromtimestamp(now, timezone.utc).date() - timedelta(days=6)
    with high_risk_archive_lock:
        return [
            {**record, "archive_only": True}
            for key, record in high_risk_archive.items()
            if key not in excluded and record.get("revision_id")
            and record.get("ptwiki_delay_verified") is True
            and str(record.get("archive_date") or "") >= cutoff.isoformat()
            and record.get("status") not in {
                "reverted", "self_reverted", "deleted", "resolved_no_action",
                "false_positive", "manual_clean", "manual_vandalism",
            }
        ]


def apply_archive_reversal(revision_id, status, reverter, reverted_at):
    key = str(revision_id)
    with high_risk_archive_lock:
        record = high_risk_archive.get(key)
        if not isinstance(record, dict) or record.get("ptwiki_delay_verified") is not True:
            return False
        if record.get("status") in {
            "reverted", "self_reverted", "deleted", "resolved_no_action",
            "false_positive", "manual_clean", "manual_vandalism",
        }:
            return False
        record["status"] = status
        record["reverted_at"] = reverted_at
        if reverter:
            record["reverted_by"] = reverter
        record.pop("prepublish_status_inferred", None)
        day = record.get("archive_date")
    save_high_risk_archive()
    queue_high_risk_daily_archive_update(day, "Atualizando reversão confirmada no arquivo")
    return True


def _posted_edit_status_monitor_loop():
    print("✅ Consultas de reversões independentes a cada 30s.")
    archive_cursor = 0
    next_check = time.monotonic()
    last_revision_check_at = None
    while True:
        wait = next_check - time.monotonic()
        if wait > 0:
            time.sleep(wait)
        started = time.monotonic()
        # Não cria consultas paralelas; se o ciclo ultrapassar 30s,
        # reinicia imediatamente e registra o atraso real.
        next_check = started + REVISION_STATUS_INTERVAL_SECONDS
        with posted_edits_lock:
            active = [dict(item) for item in posted_edits.values()
                      if item.get("status") not in (
                          "reverted", "self_reverted", "deleted",
                          "resolved_no_action", "false_positive")]
        archive = recent_archive_reversal_candidates(
            {str(item["revision_id"]) for item in active}, time.time()
        )
        if archive:
            archive_cursor %= len(archive)
            batch_size = min(REVISION_TAG_BATCH_SIZE, len(archive))
            active.extend((archive + archive)[archive_cursor:archive_cursor + batch_size])
            archive_cursor += batch_size
        if not active:
            continue
        reversal_diagnostic("ciclo_iniciado", pendentes=len(active),
                            segundos_desde_ultima_consulta=round(started - last_revision_check_at, 1)
                            if last_revision_check_at is not None else "primeira")
        last_revision_check_at = started
        reversal_diagnostic("consulta_tags_iniciada", pendentes=len(active))
        tags_by_revision = {}
        for batch_start in range(0, len(active), REVISION_TAG_BATCH_SIZE):
            revision_batch = active[batch_start:batch_start + REVISION_TAG_BATCH_SIZE]
            tags_by_revision.update(get_revision_tags_batch(
                [record["revision_id"] for record in revision_batch]))
        reversal_diagnostic("consulta_tags_concluida",
                            revisoes_retornadas=len(tags_by_revision),
                            duracao_s=round(time.monotonic() - started, 3))
        if tags_by_revision:
            _publish_latest_result(_reversal_results, (active, tags_by_revision))
        if time.monotonic() > next_check:
            reversal_diagnostic("ciclo_excedeu_intervalo",
                                duracao_s=round(time.monotonic() - started, 3),
                                lotes=(len(active) + REVISION_TAG_BATCH_SIZE - 1) // REVISION_TAG_BATCH_SIZE)


def _posted_edit_patrol_monitor_loop():
    print("✅ Consultas de patrulhamento independentes a cada 30s.")
    next_check = time.monotonic()
    while True:
        wait = next_check - time.monotonic()
        if wait > 0:
            time.sleep(wait)
        started = time.monotonic()
        next_check = started + PATROL_REQUEST_INTERVAL_SECONDS
        # Não registra consultas fictícias quando falta autenticação/permissão.
        if not wikimedia_authenticated or patrol_visibility_supported is not True:
            continue
        with posted_edits_lock:
            active = [dict(item) for item in posted_edits.values()
                      if item.get("status") not in (
                          "reverted", "self_reverted", "deleted",
                          "resolved_no_action", "false_positive", "patrolled")]
        if not active:
            continue
        statuses = get_patrol_status_batch(active)
        if statuses:
            _publish_latest_result(_patrol_results, (active, statuses))
        if time.monotonic() > next_check:
            print("⚠️ PATRULHA_DIAG etapa=ciclo_excedeu_intervalo duracao_s=",
                  round(time.monotonic() - started, 3), flush=True)


def posted_edit_patrol_monitor():
    while True:
        try:
            _posted_edit_patrol_monitor_loop()
        except Exception as exc:
            print("❌ Monitor de patrulhamento interrompido:", safe_exception(exc))
        time.sleep(15)



def posted_edit_status_monitor():
    """Reinicia somente o monitor de desfechos se uma exceção inesperada ocorrer.

    Sem esta proteção, uma exceção encerra silenciosamente a thread daemon,
    enquanto o restante do bot continua enviando alertas.
    """
    while True:
        try:
            _posted_edit_status_monitor_loop()
            print("⚠️ Monitor de reversões retornou inesperadamente; reiniciando em 15s.")
        except Exception as exc:
            print("❌ Monitor de reversões interrompido; reiniciando em 15s:", safe_exception(exc))
        time.sleep(15)


# =========================================================
# ELIMINAÇÃO DE PÁGINAS / ALERTAS PENDENTES
# =========================================================

def page_title_key(title):
    return str(title or "").replace("_", " ").strip().casefold()


def mark_pending_title_deleted(title, deleter=None, deleted_at=None):
    """
    Resolve todos os alertas pendentes de um título confirmado como eliminado.

    O status persistente é atualizado mesmo se o Telegram não permitir editar
    uma mensagem antiga. Assim, um caso já resolvido nunca continua aparecendo
    em /pendentes apenas por falha de edição da mensagem original.
    """
    title = str(title or "").strip()
    if not title:
        return 0

    title_key = page_title_key(title)
    deleted_at = float(deleted_at or time.time())

    with posted_edits_lock:
        matches = [
            dict(item)
            for item in posted_edits.values()
            if not item.get("status")
            and page_title_key(item.get("title")) == title_key
        ]

    if not matches:
        return 0

    resolved = 0

    for record in matches:
        revision_id = int(record["revision_id"])

        # Primeiro persiste a resolução lógica.
        with posted_edits_lock:
            live = posted_edits.get(str(revision_id))
            if live and not live.get("status"):
                live["status"] = "deleted"
                live["deleted_by"] = deleter
                live["deleted_at"] = deleted_at
                resolved += 1

        # Persistir antes de contatar o Telegram para sobreviver a reinícios.
        save_posted_edits()

        # Depois tenta refletir o estado na mensagem original.
        status_reply_markup = tracked_edit_reply_markup(
            revision_id,
            record.get("alert_kind", "normal"),
            include_resolution_buttons=False
        )

        new_text = message_with_status(
            record,
            "deleted",
            deleter=deleter
        )

        success = edit_telegram_message(
            record["message_id"],
            new_text,
            parse_mode="HTML",
            reply_markup=status_reply_markup
        )

        record_status_delivery(revision_id, success)
        if success:
            print(
                "🗑️ Alerta marcado como página eliminada:",
                revision_id,
                "|",
                title,
                "| por:",
                deleter or "não informado"
            )
        else:
            print(
                "ℹ️ Página eliminada confirmada; status removido das pendências "
                "mesmo sem conseguir editar a mensagem Telegram:",
                revision_id,
                "|",
                title
            )

        time.sleep(0.3)

    if resolved:
        try:
            save_posted_edits()
        except Exception as e:
            print(
                "⚠️ Erro ao salvar status de página eliminada:",
                safe_exception(e)
            )

        record_community_event(
            "delete",
            actor=deleter,
            title=title,
            timestamp=deleted_at,
            revision_id=matches[0].get("revision_id") if matches else None,
            categories=[],
            metadata={"alerts_resolved": resolved},
        )

    return resolved


def page_deletion_worker():
    """Atualiza alertas pendentes assim que EventStreams informa eliminação."""
    print("✅ Monitor de eliminação de páginas iniciado.")

    while True:
        change = page_deletion_queue.get()
        try:
            title = str(change.get("title") or "").strip()
            deleter = str(change.get("user") or "").strip() or None

            if title:
                if change.get("log_action", "delete") == "delete":
                    mark_pending_title_deleted(
                        title,
                        deleter=deleter,
                        deleted_at=time.time(),
                    )
                if high_risk_publish_enabled():
                    records = [record for record in ptwiki_publishable_high_risk_records()
                               if page_title_key(record.get("title")) == page_title_key(title)]
                    queue_high_risk_visibility_updates(records)

        except Exception as e:
            print("⚠️ Erro ao processar eliminação de página:", safe_exception(e))
        finally:
            page_deletion_queue.task_done()


def get_missing_pending_titles(titles):
    """
    Consulta existência atual dos títulos em lotes.
    Retorna apenas títulos que a API informa como inexistentes.
    """
    unique = []
    seen = set()

    for title in titles:
        title = str(title or "").strip()
        key = page_title_key(title)
        if title and key not in seen:
            seen.add(key)
            unique.append(title)

    missing = []

    for start in range(0, len(unique), PENDING_PAGE_BATCH_SIZE):
        batch = unique[start:start + PENDING_PAGE_BATCH_SIZE]

        try:
            response = wikimedia_session.get(
                WIKIPEDIA_API,
                params={
                    "action": "query",
                    "format": "json",
                    "formatversion": 2,
                    "prop": "info",
                    "titles": "|".join(batch),
                },
                timeout=25,
            )
            response.raise_for_status()
            data = response.json()

            for page in data.get("query", {}).get("pages", []):
                if page.get("missing") is True or "missing" in page:
                    title = str(page.get("title") or "").strip()
                    if title:
                        missing.append(title)

        except Exception as e:
            print(
                "⚠️ Erro ao verificar existência de páginas pendentes:",
                safe_exception(e)
            )

    return missing


def get_latest_deletion_log(title):
    """
    Confirma que um título inexistente foi realmente eliminado.
    Evita classificar como 'deleted' um título ausente por outros motivos
    (por exemplo, movimentação sem deixar redirecionamento).
    """
    try:
        response = wikimedia_session.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "logevents",
                "letype": "delete",
                "leaction": "delete/delete",
                "letitle": title,
                "leprop": "title|user|timestamp|type|details",
                "lelimit": 1,
                "ledir": "older",
            },
            timeout=25,
        )
        response.raise_for_status()
        events = response.json().get("query", {}).get("logevents", [])

        if not events:
            return None

        event = events[0]
        return {
            "title": str(event.get("title") or title),
            "user": str(event.get("user") or "").strip() or None,
            "timestamp": event.get("timestamp"),
        }

    except Exception as e:
        print(
            "⚠️ Erro ao consultar registro de eliminação:",
            safe_exception(e)
        )
        return None


def parse_mediawiki_timestamp(value):
    if not value:
        return None
    try:
        return datetime.strptime(
            str(value),
            "%Y-%m-%dT%H:%M:%SZ"
        ).replace(tzinfo=timezone.utc).timestamp()
    except Exception:
        return None


def reconcile_pending_resolutions():
    """
    Revisão complementar das pendências.

    Reversão e patrulhamento continuam sendo tratados pelos monitores
    existentes. Aqui procuramos especialmente eliminações que possam ter
    ocorrido enquanto o bot estava offline ou durante um redeploy.
    """
    items = get_pending_posted_edits()

    if not items:
        return {
            "checked": 0,
            "missing": 0,
            "deleted_titles": 0,
            "resolved_alerts": 0,
        }

    titles = [
        item.get("title")
        for item in items
        if item.get("title")
    ]

    missing_titles = get_missing_pending_titles(titles)
    deleted_titles = 0
    resolved_alerts = 0

    for title in missing_titles:
        deletion = get_latest_deletion_log(title)

        # Só encerra como eliminada quando há confirmação no log.
        if not deletion:
            continue

        deleted_titles += 1
        resolved_alerts += mark_pending_title_deleted(
            deletion.get("title") or title,
            deleter=deletion.get("user"),
            deleted_at=parse_mediawiki_timestamp(
                deletion.get("timestamp")
            ) or time.time(),
        )

    return {
        "checked": len(items),
        "missing": len(missing_titles),
        "deleted_titles": deleted_titles,
        "resolved_alerts": resolved_alerts,
    }


def pending_resolution_reconciliation_scheduler():
    """
    Faz uma revisão logo após o início e depois a cada 30 minutos.
    Isso recupera eliminações perdidas em períodos de indisponibilidade.
    """
    time.sleep(8)

    while True:
        try:
            result = reconcile_pending_resolutions()
            if result["resolved_alerts"]:
                print(
                    "🧹 Reconciliação de pendências:",
                    result["resolved_alerts"],
                    "alerta(s) removido(s) como página eliminada."
                )
        except Exception as e:
            print(
                "⚠️ Erro na reconciliação de pendências:",
                safe_exception(e)
            )

        time.sleep(PENDING_RECONCILE_INTERVAL_SECONDS)


def manual_pending_reconciliation(chat_id):
    try:
        send_telegram_message(
            "🔎 Revisando avisos pendentes e procurando páginas eliminadas...",
            chat_id=chat_id,
        )

        result = reconcile_pending_resolutions()

        send_telegram_message(
            (
                "🧹 Revisão de pendências concluída\n\n"
                f"📋 Pendências verificadas: {result['checked']}\n"
                f"❓ Títulos atualmente inexistentes: {result['missing']}\n"
                f"🗑️ Páginas com eliminação confirmada: {result['deleted_titles']}\n"
                f"✅ Avisos removidos das pendências: {result['resolved_alerts']}\n\n"
                "↩️ Reversões e ✅ patrulhamentos continuam sendo tratados "
                "pelos monitores normais do bot."
            ),
            chat_id=chat_id,
        )

    except Exception as e:
        send_telegram_message(
            "❌ Não foi possível concluir a revisão das pendências.",
            chat_id=chat_id,
        )
        print(
            "⚠️ Erro na revisão manual de pendências:",
            safe_exception(e)
        )


# =========================================================
# RESUMO PERIÓDICO DE ALERTAS PENDENTES
# =========================================================

def load_pending_summary_state():
    global pending_summary_state
    data = load_json(PENDING_SUMMARY_STATE_FILE, {})
    loaded = {"last_sent_at": 0.0, "last_signature": ""}
    if isinstance(data, dict):
        try:
            loaded["last_sent_at"] = float(data.get("last_sent_at", 0) or 0)
        except Exception:
            pass
        signature = data.get("last_signature", "")
        if isinstance(signature, str):
            loaded["last_signature"] = signature
    with pending_summary_lock:
        pending_summary_state = loaded
    print("✅ Estado do resumo de pendências carregado.")


def save_pending_summary_state():
    with pending_summary_persist_lock:
        with pending_summary_lock:
            data = dict(pending_summary_state)
        atomic_write_json(PENDING_SUMMARY_STATE_FILE, data)


def telegram_post_url(message_id):
    if not message_id:
        return None
    channel = str(TELEGRAM_CHANNEL or "").strip()
    if channel.startswith("@"):
        username = channel[1:]
        if username:
            return f"https://t.me/{username}/{int(message_id)}"
    return None


def get_pending_posted_edits():
    cleanup_posted_edits()
    now = time.time()
    with posted_edits_lock:
        items = [
            dict(item)
            for key, item in posted_edits.items()
            if not item.get("status")
            and posted_edit_is_within_retention(key, item, now=now)
        ]
    # Visão geral padrão: cronológica, do mais antigo para o mais recente.
    items.sort(key=lambda item: float(item.get("posted_at", 0)))
    return items


def detection_score_map():
    """Mapa revision_id -> (score final, revert risk) para compatibilidade
    com alertas antigos que ainda não têm final_score salvo em posted_edits."""
    result = {}
    with detection_stats_lock:
        for item in detection_stats.get("records", []):
            try:
                rid = int(item.get("revision_id"))
            except Exception:
                continue
            result[rid] = (
                item.get("score"),
                item.get("revert_risk"),
            )
    return result


def pending_item_risk_values(item, score_map=None):
    score = item.get("final_score")
    risk = item.get("revert_risk")

    try:
        rid = int(item.get("revision_id"))
    except Exception:
        rid = None

    if score_map is not None and rid in score_map:
        old_score, old_risk = score_map[rid]
        if score is None:
            score = old_score
        if risk is None:
            risk = old_risk

    try:
        score = float(score) if score is not None else None
    except Exception:
        score = None

    try:
        risk = float(risk) if risk is not None else None
    except Exception:
        risk = None

    return score, risk


def pending_summary_signature(items):
    values = []
    for item in items:
        try:
            revision_id = int(item.get("revision_id"))
            message_id = int(item.get("message_id"))
        except Exception:
            continue
        values.append(f"{revision_id}:{message_id}")
    return "|".join(values)


def pending_kind_label(item):
    kind = str(item.get("alert_kind") or "normal")
    if kind == "observed":
        return " · 👤 conta observada"
    if kind == "watched":
        return " · 👁 página vigiada"
    return ""


def pending_item_html(item, number=None, score_map=None):
    link = telegram_post_url(item.get("message_id"))
    if not link:
        return None

    title = html.escape(str(item.get("title") or "Sem título"))
    username = html.escape(str(item.get("username") or "Desconhecido"))
    age = format_age(float(item.get("posted_at", 0) or 0))
    score, risk = pending_item_risk_values(item, score_map)

    prefix = f"{number}. " if number is not None else "• "
    line1 = f'{prefix}<b>{title}</b> — {username}{pending_kind_label(item)}'

    details = []
    if risk is not None:
        details.append(f"📊 <b>Risco de reversão:</b> {risk:.0%}")
    if score is not None and (risk is None or abs(score - risk) >= 0.005):
        details.append(f"🎯 Score: {score:.0%}")
    details.append(f"⏳ {age}")
    line2 = " · ".join(details)
    line3 = f'🔗 <a href="{html.escape(link, quote=True)}">Ver aviso</a>'

    return f"{line1}\n{line2}\n{line3}"


def build_pending_page(items, page=0):
    total = len(items)
    if total == 0:
        return "🕒 <b>Avisos pendentes</b>\n\n✅ Nenhum aviso pendente.", None

    pages = max(1, (total + PENDING_COMMAND_PAGE_SIZE - 1) // PENDING_COMMAND_PAGE_SIZE)
    page = max(0, min(int(page), pages - 1))
    start = page * PENDING_COMMAND_PAGE_SIZE
    visible = items[start:start + PENDING_COMMAND_PAGE_SIZE]
    score_map = detection_score_map()

    blocks = []
    for offset, item in enumerate(visible, start=start + 1):
        rendered = pending_item_html(item, number=offset, score_map=score_map)
        if rendered:
            blocks.append(rendered)

    text = (
        "🕒 <b>Avisos pendentes</b>\n"
        "Ordem: mais antigo → mais recente\n\n"
        + "\n\n".join(blocks)
        + f"\n\n📄 Página {page + 1}/{pages} · {total} avisos pendentes"
    )

    buttons = []
    row = []
    if page > 0:
        row.append({"text": "◀️ Anterior", "callback_data": f"pend:{page - 1}"})
    if page < pages - 1:
        row.append({"text": "Próxima ▶️", "callback_data": f"pend:{page + 1}"})
    if row:
        buttons.append(row)

    markup = {"inline_keyboard": buttons} if buttons else None
    return text, markup


def prioritized_pending_items(items):
    score_map = detection_score_map()

    def key(item):
        score, risk = pending_item_risk_values(item, score_map)
        has_detector_value = score is not None or risk is not None
        return (
            0 if has_detector_value else 1,
            -(score if score is not None else -1),
            -(risk if risk is not None else -1),
            float(item.get("posted_at", 0)),
        )

    return sorted(items, key=key)


def build_pending_summary_message(items):
    total = len(items)
    prioritized = prioritized_pending_items(items)
    visible = prioritized[:PENDING_SUMMARY_MAX_ITEMS]
    score_map = detection_score_map()

    blocks = []
    for number, item in enumerate(visible, start=1):
        rendered = pending_item_html(item, number=number, score_map=score_map)
        if rendered:
            blocks.append(rendered)

    if not blocks:
        return None

    return (
        "⚠️ <b>Avisos pendentes prioritários</b>\n"
        "Ordem: maior prioridade de risco\n\n"
        + "\n\n".join(blocks)
        + f"\n\n📊 <b>{total} avisos pendentes no total</b>"
        + f"\nExibindo os {len(blocks)} de maior prioridade."
    )


def pending_alerts_summary_scheduler():
    print("✅ Resumo de pendências: a cada 2 horas, top 10 por prioridade, 48h (alto risco: 7 dias).")
    with pending_summary_lock:
        never_sent = not pending_summary_state.get("last_sent_at")
    if never_sent:
        with pending_summary_lock:
            pending_summary_state["last_sent_at"] = time.time()
        try:
            save_pending_summary_state()
        except Exception:
            pass

    while True:
        time.sleep(60)
        try:
            now = time.time()
            with pending_summary_lock:
                last_sent_at = float(pending_summary_state.get("last_sent_at", 0) or 0)
                last_signature = str(pending_summary_state.get("last_signature", "") or "")

            if now - last_sent_at < PENDING_SUMMARY_INTERVAL_SECONDS:
                continue

            items = get_pending_posted_edits()
            if not items:
                with pending_summary_lock:
                    pending_summary_state["last_sent_at"] = now
                    pending_summary_state["last_signature"] = ""
                save_pending_summary_state()
                continue

            # Assinatura da fila inteira. Se nada mudou, não repete o resumo.
            signature = pending_summary_signature(items)
            if signature == last_signature:
                with pending_summary_lock:
                    pending_summary_state["last_sent_at"] = now
                save_pending_summary_state()
                print("ℹ️ Resumo de pendências não publicado: lista inalterada.")
                continue

            # Revalidar contra o estado atual, pois o monitor pode ter
            # encerrado alertas enquanto o resumo era preparado.
            current_ids = {
                str(item.get("revision_id")) for item in get_pending_posted_edits()
            }
            items = [
                item for item in items
                if str(item.get("revision_id")) in current_ids
            ]
            if not items:
                continue
            signature = pending_summary_signature(items)
            message = build_pending_summary_message(items)
            if not message:
                with pending_summary_lock:
                    pending_summary_state["last_sent_at"] = now
                save_pending_summary_state()
                continue

            result = send_telegram_message(
                message,
                parse_mode="HTML",
                reply_markup={
                    "inline_keyboard": [
                        [
                            {
                                "text": "📋 Ver todos os pendentes",
                                "callback_data": "pend:0",
                            }
                        ]
                    ]
                },
            )
            if result:
                with pending_summary_lock:
                    pending_summary_state["last_sent_at"] = now
                    pending_summary_state["last_signature"] = signature
                save_pending_summary_state()
                print("✅ Resumo prioritário de pendências publicado:", len(items), "alertas.")

        except Exception as e:
            print("⚠️ Erro no resumo de pendências:", safe_exception(e))


# =========================================================
# TELEGRAM SENDER
# =========================================================

def telegram_sender():
    while True:
        item = telegram_queue.get()

        try:
            result = send_telegram_message(
                item["message"],
                parse_mode=item.get(
                    "parse_mode"
                ),
                reply_markup=item.get("reply_markup")
            )

            if result:
                print(
                    "✅ Telegram confirmou envio:",
                    item["title"]
                )

                if item.get("track_revision"):
                    register_posted_edit(
                        item,
                        result
                    )

            else:
                record_status_operation("telegram_error", "Envio ao Telegram não confirmado")
        except Exception as e:
            record_status_operation("telegram_error", "Falha no envio ao Telegram")
            print("❌ Erro sender:", safe_exception(e))

        finally:
            telegram_queue.task_done()

        time.sleep(1)


# =========================================================
# AÇÕES REVERSÍVEIS / BOTÕES DE DESFAZER
# =========================================================

def save_reversible_actions():
    with reversible_actions_persist_lock:
        with reversible_actions_lock:
            data = list(reversible_actions.values())
        atomic_write_json(REVERSIBLE_ACTIONS_FILE, data)


def cleanup_reversible_actions(save=True):
    cutoff = time.time() - REVERSIBLE_ACTION_TTL_SECONDS

    with reversible_actions_lock:
        expired = [
            token
            for token, item in reversible_actions.items()
            if float(item.get("created_at") or 0) < cutoff
        ]
        for token in expired:
            reversible_actions.pop(token, None)

    if expired and save:
        try:
            save_reversible_actions()
        except Exception as e:
            print(
                "⚠️ Erro ao limpar ações reversíveis:",
                safe_exception(e)
            )


def load_reversible_actions():
    global reversible_actions

    data = load_json(REVERSIBLE_ACTIONS_FILE, [])
    loaded = {}
    cutoff = time.time() - REVERSIBLE_ACTION_TTL_SECONDS

    if isinstance(data, list):
        for item in data:
            if not isinstance(item, dict):
                continue
            token = str(item.get("token") or "").strip()
            action = str(item.get("action") or "").strip()
            target = str(item.get("target") or "").strip()
            created_at = float(item.get("created_at") or 0)

            if not token or not action or not target or created_at < cutoff:
                continue

            loaded[token] = {
                "token": token,
                "action": action,
                "target": target,
                "created_at": created_at,
            }

    with reversible_actions_lock:
        reversible_actions = loaded

    print("✅ Ações reversíveis carregadas:", len(loaded))

    try:
        save_reversible_actions()
    except Exception:
        pass


def reversible_action_markup(action, target, label):
    """
    Cria um botão persistente para executar a ação oposta.
    O callback carrega apenas um token curto; alvo e ação ficam em /data.
    """
    cleanup_reversible_actions(save=False)

    token = secrets.token_hex(8)
    item = {
        "token": token,
        "action": str(action),
        "target": str(target),
        "created_at": time.time(),
    }

    with reversible_actions_lock:
        reversible_actions[token] = item

    try:
        save_reversible_actions()
    except Exception as e:
        print(
            "⚠️ Não foi possível persistir botão reversível:",
            safe_exception(e)
        )

    return {
        "inline_keyboard": [
            [
                {
                    "text": label,
                    "callback_data": f"act:{token}",
                }
            ]
        ]
    }


def get_reversible_action(token):
    cleanup_reversible_actions()

    with reversible_actions_lock:
        item = reversible_actions.get(token)
        return dict(item) if item else None


def inverse_action_spec(action):
    mapping = {
        "observe": ("unobserve", "⛔ Desobservar"),
        "unobserve": ("observe", "🔎 Observar novamente (6h)"),
        "ignore": ("unignore", "👀 Deixar de ignorar"),
        "unignore": ("ignore", "🙈 Ignorar novamente (6h)"),
        "watch_perm": ("unwatch", "🙈 Desvigiar"),
        "watch_temp": ("unwatch", "🙈 Desvigiar"),
        "unwatch": ("watch_perm", "👁 Vigiar novamente"),
        "watch_filter": ("unwatch_filter", "🛑 Desvigiar filtro"),
        "unwatch_filter": ("watch_filter", "🛡 Vigiar filtro novamente"),
    }
    return mapping.get(action)


def execute_reversible_action(action, target):
    """
    Executa uma ação pedida por botão de desfazer/refazer.
    Retorna (success, changed, message, parse_mode).
    """
    if action == "observe":
        username = normalize_username(target) or target
        success = observe_user(username)
        return (
            success,
            success,
            (
                "🔎 Conta colocada em observação\n\n"
                f"👤 {user_contributions_link_html(username)}\n"
                "⏳ Duração: 6 horas"
            ),
            "HTML",
        )

    if action == "unobserve":
        username = normalize_username(target) or target
        success, removed = stop_observing_user(username)
        return (
            success,
            removed,
            (
                "⛔ Observação encerrada\n\n"
                f"👤 {user_contributions_link_html(username)}"
            ),
            "HTML",
        )

    if action == "ignore":
        username = normalize_username(target) or target
        success = ignore_user(username)
        return (
            success,
            success,
            (
                "🙈 Conta temporariamente ignorada\n\n"
                f"👤 {user_contributions_link_html(username)}\n"
                "⏳ Duração: 6 horas"
            ),
            "HTML",
        )

    if action == "unignore":
        username = normalize_username(target) or target
        success, removed = stop_ignoring_user(username)
        return (
            success,
            removed,
            (
                "👀 Conta removida da lista de ignoradas\n\n"
                f"👤 {user_contributions_link_html(username)}"
            ),
            "HTML",
        )

    if action == "watch_perm":
        title = normalize_page_title(target) or target
        success, added = add_watched_page(title)
        return (
            success,
            added,
            f"👁 {telegram_page_link_html(title)} adicionada à vigilância.",
            "HTML",
        )

    if action == "watch_temp":
        title = normalize_page_title(target) or target
        success = add_temporary_watched_page(title)
        return (
            success,
            success,
            (
                "👁 Página colocada em vigilância\n\n"
                f"📝 {telegram_page_link_html(title)}\n"
                "⏳ Duração: 6 horas"
            ),
            "HTML",
        )

    if action == "unwatch":
        title = normalize_page_title(target) or target
        success, removed = remove_any_watched_page(title)
        return (
            success,
            removed,
            f"🙈 {title} removida da vigilância.",
            None,
        )

    if action == "watch_filter":
        filter_id = normalize_filter_id(target)
        success, added, info = add_abuse_filter(filter_id)

        if not success and info and info.get("private"):
            message = (
                f"🔒 Filtro {filter_id} é privado\n"
                "Não adicionado. Filtros privados não podem ser "
                "adicionados à vigilância com base nos direitos atuais "
                "da conta TelesGramBot."
            )
            # "success" aqui apenas permite que a mensagem explicativa seja
            # entregue pelo fluxo do botão; "changed=False" impede inversão.
            return True, False, message, None

        description = info.get("description") if info else None
        message = (
            "🛡 Filtro adicionado à vigilância\n\n"
            f"🔢 Filtro: {filter_id}"
        )
        if description:
            message += f"\n📋 {description}"
        return success, added, message, None

    if action == "unwatch_filter":
        filter_id = normalize_filter_id(target)
        success, removed = remove_abuse_filter(filter_id)
        return (
            success,
            removed,
            f"🛑 Filtro {filter_id} removido da vigilância.",
            None,
        )

    return False, False, "❌ Ação desconhecida.", None


def process_reversible_action_callback(callback, token):
    callback_id = callback.get("id")
    callback_message = callback.get("message") or {}
    callback_chat = callback_message.get("chat") or {}

    if not is_target_channel(callback_chat):
        answer_callback_query(
            callback_id,
            "Este botão só funciona no canal configurado."
        )
        return

    clicker = callback.get("from") or {}
    clicker_id = clicker.get("id")

    if not clicker_id or not telegram_user_is_channel_admin(clicker_id):
        answer_callback_query(
            callback_id,
            "Apenas administradores do canal podem executar esta ação."
        )
        return

    item = get_reversible_action(token)
    if not item:
        answer_callback_query(
            callback_id,
            "Este botão expirou ou não está mais disponível."
        )
        return

    action = item["action"]
    target = item["target"]

    success, changed, message, parse_mode = execute_reversible_action(
        action,
        target
    )

    if not success:
        answer_callback_query(callback_id, "Não foi possível executar a ação.")
        return

    if not changed:
        answer_callback_query(
            callback_id,
            "A situação já estava nesse estado."
        )
        return

    answer_callback_query(callback_id, "Ação executada.")

    inverse = inverse_action_spec(action)
    reply_markup = None
    if inverse:
        inverse_action, label = inverse

        # Se desfizermos uma vigilância temporária, o botão de refazer deve
        # restaurar também o caráter temporário.
        if action == "unwatch":
            # Botões criados a partir de "watch_temp" usam alvo especial
            # apenas quando explicitamente solicitado pelo chamador.
            pass

        reply_markup = reversible_action_markup(
            inverse_action,
            target,
            label
        )

    actor = telegram_person_display_name(clicker)
    if actor:
        if parse_mode == "HTML":
            message += f"\n\n👮 Ação por {html.escape(actor)}"
        else:
            message += f"\n\n👮 Ação por {actor}"

    send_telegram_message(
        message,
        chat_id=TELEGRAM_CHANNEL,
        parse_mode=parse_mode,
        reply_markup=reply_markup,
    )


# =========================================================
# NORMALIZAÇÃO DE PÁGINA / USUÁRIOS
# =========================================================

def normalize_page_title(title):
    title = title.strip()

    if not title:
        return None

    try:
        response = requests.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "titles": title,
            },
            headers=HEADERS,
            timeout=20
        )

        response.raise_for_status()

        pages = (
            response.json()
            .get("query", {})
            .get("pages", [])
        )

        if not pages:
            return None

        page = pages[0]

        if "missing" in page:
            return None

        return page.get("title")

    except Exception as e:
        print(
            "⚠️ Erro ao normalizar página:",
            safe_exception(e)
        )
        return None


def get_user_info(username, use_cache=True, raise_on_error=False):
    now = time.time()

    if use_cache:
        cached = user_cache.get(username)

        if (
            cached
            and
            now - cached.get("cached_at", 0)
            <
            USER_CACHE_SECONDS
        ):
            return cached

    try:
        response = requests.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "users",
                "ususers": username,
                "usprop": (
                    "editcount|registration|"
                    "groups|blockinfo"
                ),
            },
            headers=HEADERS,
            timeout=20
        )

        response.raise_for_status()

        data = response.json()
        if data.get("error") or "query" not in data:
            raise ValueError("Resposta inesperada da API de usuários: " + str(data.get("error", "sem query")))
        users = data["query"].get("users", [])

        if not users:
            raise ValueError("API não retornou a lista de usuários")

        user = users[0]

        if "missing" in user:
            return None

        result = {
            "name": user.get("name", username),
            "editcount": user.get("editcount", 0),
            "registration": user.get("registration"),
            "groups": user.get("groups", []),
            "blockid": user.get("blockid"),
            "cached_at": now,
        }

        user_cache[username] = result
        return result

    except Exception as e:
        print(
            "⚠️ Erro ao consultar usuário:",
            username,
            safe_exception(e)
        )
        if raise_on_error:
            raise
        return None


def normalize_username(username):
    username = (
        username
        .replace("_", " ")
        .strip()
    )

    info = get_user_info(
        username,
        use_cache=False
    )

    if info is None:
        return None

    return info.get("name")


def has_previous_block(username):
    try:
        response = requests.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "logevents",
                "letype": "block",
                "letitle": f"Usuário:{username}",
                "lelimit": 1,
            },
            headers=HEADERS,
            timeout=20
        )

        response.raise_for_status()

        events = (
            response.json()
            .get("query", {})
            .get("logevents", [])
        )

        return bool(events)

    except Exception:
        return False


GROUP_NAMES = {
    "*": "usuário",
    "user": "usuário registrado",
    "autoconfirmed": "autoconfirmado",
    "confirmed": "confirmado",
    "extendedconfirmed": "autoconfirmado estendido",
    "autoreviewer": "autorrevisor",
    "rollbacker": "reversor",
    "eliminator": "eliminador",
    "sysop": "administrador",
    "bureaucrat": "burocrata",
    "interface-admin": "administrador de interface",
    "accountcreator": "criador de contas",
    "checkuser": "verificador",
    "suppress": "oversight",
    "ipblock-exempt": "isento de bloqueio de IP",
}


def format_groups(groups):
    if not groups:
        return "nenhum grupo especial"

    formatted = []

    for group in groups:
        name = GROUP_NAMES.get(group, group)

        if name not in formatted:
            formatted.append(name)

    return ", ".join(formatted)


def is_wikipedia_admin(username):
    if is_ip_address(username):
        return False

    info = get_user_info(username)

    if info is None:
        # Fail-open, como na versão anterior:
        # não perder alertas de páginas vigiadas.
        return False

    return "sysop" in info.get("groups", [])


def should_evaluate_user(username):
    if not username:
        return True

    if is_ip_address(username):
        return True

    info = get_user_info(username)

    if info is None:
        return True

    if info.get("editcount", 0) > MAX_USER_EDITS:
        return False

    registration = info.get("registration")

    if registration:
        try:
            created = datetime.fromisoformat(
                registration.replace(
                    "Z",
                    "+00:00"
                )
            )

            age_days = (
                datetime.now(timezone.utc)
                -
                created
            ).total_seconds() / 86400

            if age_days > MAX_ACCOUNT_AGE_DAYS:
                return False

        except Exception:
            pass

    return True


# =========================================================
# /CONTA
# =========================================================

def build_account_message(username):
    try:
        info = get_user_info(
            username,
            use_cache=False,
            raise_on_error=True
        )
    except Exception:
        return (
            "⚠️ Não foi possível consultar a Wikipédia agora. "
            "Tente novamente em alguns instantes.",
            None
        )

    if info is None:
        return (
            f"❌ Conta não encontrada: {username}",
            None
        )

    username = info.get("name", username)
    editcount = info.get("editcount", 0)
    registration = info.get("registration")

    if registration:
        try:
            created = datetime.fromisoformat(
                registration.replace(
                    "Z",
                    "+00:00"
                )
            )

            age_days = int(
                (
                    datetime.now(timezone.utc)
                    -
                    created
                ).total_seconds()
                /
                86400
            )

            creation_text = f"{age_days} dias"

        except Exception:
            creation_text = "indisponível"

    else:
        creation_text = "indisponível"

    groups = format_groups(
        info.get("groups", [])
    )

    if info.get("blockid"):
        block_status = "🔴 ativo"
    elif has_previous_block(username):
        block_status = "🟡 bloqueio prévio"
    else:
        block_status = "🟢 nenhum"

    # Codificar o título completo uma única vez. Não codificar o nome
    # separadamente e depois recodificar a URL na formatação do Telegram.
    user_title = "Usuário:" + username.replace(" ", "_")
    user_url = "https://pt.wikipedia.org/wiki/" + quote(user_title, safe=":")

    message = (
        f'👤 <a href="{html.escape(user_url, quote=True)}">'
        f"{html.escape(username)}</a>\n\n"
        f"✏️ Edições na Wikipédia em português: "
        f"{editcount}\n"
        f"📅 Idade da conta: {creation_text}\n"
        f"🔑 Direitos de usuário: "
        f"{html.escape(groups)}\n"
        f"🚫 Bloqueio: {block_status}"
    )

    return message, "HTML"


# =========================================================
# BLOQUEIOS
# =========================================================

def get_block_log_details(log_id):
    try:
        response = requests.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "logevents",
                "leids": log_id,
                "leprop": (
                    "ids|title|type|user|"
                    "timestamp|comment|details"
                ),
            },
            headers=HEADERS,
            timeout=20
        )

        response.raise_for_status()

        events = (
            response.json()
            .get("query", {})
            .get("logevents", [])
        )

        return events[0] if events else None

    except Exception as e:
        print(
            "⚠️ Erro ao obter detalhes do bloqueio:",
            log_id,
            safe_exception(e)
        )
        return None


def extract_block_target(title):
    if not title:
        return "Desconhecido"

    # O título de eventos de bloqueio pode vir localizado pela wiki.
    # Na ptwiki, além de "Usuário:", alguns eventos podem usar
    # "Usuário(a):". Removemos qualquer prefixo de namespace antes
    # de montar o link para evitar "Usuário:Usuário(a):Nome".
    for prefix in (
        "Usuário(a):",
        "Usuário:",
        "Usuario(a):",
        "Usuario:",
        "User:"
    ):
        if title.casefold().startswith(prefix.casefold()):
            return title[len(prefix):].strip()

    return title.strip()


def translate_duration_text(value):
    if value is None:
        return "não informada"

    value = str(value).strip()

    if not value:
        return "não informada"

    if value.lower() in (
        "infinite",
        "infinity",
        "indefinite",
        "indefinitely",
        "never",
    ):
        return "indefinido"

    replacements = [
        ("seconds", "segundos"),
        ("second", "segundo"),
        ("minutes", "minutos"),
        ("minute", "minuto"),
        ("hours", "horas"),
        ("hour", "hora"),
        ("days", "dias"),
        ("day", "dia"),
        ("weeks", "semanas"),
        ("week", "semana"),
        ("months", "meses"),
        ("month", "mês"),
        ("years", "anos"),
        ("year", "ano"),
    ]

    translated = value

    for english, portuguese in replacements:
        translated = re.sub(
            rf"\b{english}\b",
            portuguese,
            translated,
            flags=re.I
        )

    return translated


def duration_from_expiry(expiry, timestamp=None):
    if not expiry:
        return "não informada"

    expiry_text = str(expiry).strip()

    if expiry_text.lower() in (
        "infinite",
        "infinity",
        "indefinite",
        "indefinitely",
        "never",
    ):
        return "indefinido"

    if not re.match(
        r"^\d{4}-\d{2}-\d{2}",
        expiry_text
    ):
        return translate_duration_text(
            expiry_text
        )

    try:
        expiry_dt = datetime.fromisoformat(
            expiry_text.replace(
                "Z",
                "+00:00"
            )
        )

        if timestamp:
            start_dt = datetime.fromisoformat(
                str(timestamp).replace(
                    "Z",
                    "+00:00"
                )
            )
        else:
            start_dt = datetime.now(
                timezone.utc
            )

        total_seconds = int(
            (
                expiry_dt
                -
                start_dt
            ).total_seconds()
        )

        if total_seconds <= 0:
            return "expirado"

        days = total_seconds // 86400
        hours = (
            total_seconds % 86400
        ) // 3600
        minutes = (
            total_seconds % 3600
        ) // 60

        if days >= 365:
            years = days // 365
            remaining_days = days % 365

            if remaining_days:
                return (
                    f"{years} ano(s) e "
                    f"{remaining_days} dia(s)"
                )

            return f"{years} ano(s)"

        if days:
            if hours:
                return (
                    f"{days} dia(s) e "
                    f"{hours} hora(s)"
                )

            return f"{days} dia(s)"

        if hours:
            if minutes:
                return (
                    f"{hours} hora(s) e "
                    f"{minutes} minuto(s)"
                )

            return f"{hours} hora(s)"

        return f"{max(1, minutes)} minuto(s)"

    except Exception:
        return translate_duration_text(
            expiry_text
        )


def get_block_duration(event, fallback_change=None):
    params = event.get("params", {})

    if not isinstance(params, dict):
        params = {}

    duration = params.get("duration")

    if duration:
        return translate_duration_text(duration)

    expiry = params.get("expiry")

    if expiry:
        return duration_from_expiry(
            expiry,
            event.get("timestamp")
        )

    if fallback_change:
        stream_params = fallback_change.get(
            "log_params",
            {}
        )

        if isinstance(stream_params, dict):
            duration = stream_params.get("duration")

            if duration:
                return translate_duration_text(
                    duration
                )

            expiry = stream_params.get("expiry")

            if expiry:
                return duration_from_expiry(
                    expiry,
                    fallback_change.get(
                        "timestamp"
                    )
                )

    return "não informada"


def general_block_log_url():
    return (
        "https://pt.wikipedia.org/w/index.php"
        "?title=Special:Log&type=block"
    )


def format_block_burst_message():
    url = general_block_log_url()

    return (
        "⚠️ <b>Mais de 5 bloqueios no mesmo minuto</b>\n\n"
        "Mais de 5 bloqueios ou reaplicações de bloqueio foram "
        "efetuados neste minuto. Para evitar flooding, os alertas "
        "individuais adicionais foram suprimidos.\n\n"
        f'🔗 <a href="{html.escape(url, quote=True)}">Ver registro de bloqueios</a>'
    )


def handle_block_event(change):
    """
    Aplica o limite de flooding antes de consultar detalhes do log.

    Os cinco primeiros eventos de cada minuto seguem para block_queue.
    No sexto evento, é enviada uma única mensagem-resumo e o próprio
    evento, assim como os seguintes no mesmo minuto, não gera consulta
    adicional a list=logevents.
    """
    now = time.time()
    minute_bucket = int(now // 60)
    send_summary = False
    allow_individual = False

    with block_rate_lock:
        if block_rate_state["minute_bucket"] != minute_bucket:
            block_rate_state["minute_bucket"] = minute_bucket
            block_rate_state["count"] = 0
            block_rate_state["summary_sent"] = False

        block_rate_state["count"] += 1
        count = block_rate_state["count"]

        if count <= MAX_BLOCK_ALERTS_PER_MINUTE:
            allow_individual = True
        elif not block_rate_state["summary_sent"]:
            block_rate_state["summary_sent"] = True
            send_summary = True

    if allow_individual:
        block_queue.put(change)
        print(
            "🔒 Evento de bloqueio aceito:",
            change.get("title"),
            "| minuto:",
            minute_bucket,
            "| posição:",
            count,
        )
        return

    if send_summary:
        telegram_queue.put(
            {
                "message": format_block_burst_message(),
                "title": "Muitos bloqueios",
                "parse_mode": "HTML",
            }
        )
        print(
            "⚠️ Mais de 5 bloqueios no mesmo minuto; "
            "alertas individuais adicionais suprimidos."
        )
    else:
        print(
            "⏭️ Bloqueio suprimido por limite anti-flood:",
            change.get("title"),
            "| posição:",
            count,
        )


def block_log_url(target):
    encoded_target = quote(
        f"Usuário:{target}",
        safe=""
    )

    return (
        "https://pt.wikipedia.org/w/index.php"
        "?title=Special:Log"
        "&type=block"
        f"&page={encoded_target}"
    )


def format_block_message(event, change):
    title = (
        event.get("title")
        or
        change.get("title")
        or
        ""
    )

    target = extract_block_target(title)

    reason = (
        event.get("comment")
        or
        change.get("comment")
        or
        "Motivo não informado"
    )

    blocker = (
        event.get("user")
        or
        change.get("user")
        or
        "Desconhecido"
    )

    duration = get_block_duration(
        event,
        change
    )

    action = (
        event.get("action")
        or
        change.get("log_action")
        or
        "block"
    )

    heading = (
        "🔒 Bloqueio alterado/reaplicado"
        if action == "reblock"
        else
        "🔒 Bloqueio aplicado"
    )

    target_url = block_log_url(target)

    automatic_line = ""
    if event.get("_post_block_observation_scheduled"):
        automatic_line = (
            "\n\n🔎 Observação automática programada\n"
            "A conta será observada por 6 horas após o término do bloqueio."
        )

    return (
        f"{heading}\n\n"
        f'👤 <a href="{html.escape(target_url, quote=True)}">'
        f"{html.escape(target)}</a>\n"
        f"📌 Motivo: {html.escape(reason)}\n"
        f"⏳ Duração: {html.escape(duration)}\n"
        f"🛡 Aplicado por: "
        f"{html.escape(blocker)}"
        f"{automatic_line}"
    )


def block_worker():
    print("✅ Monitor de bloqueios iniciado.")

    while True:
        change = block_queue.get()

        try:
            log_id = change.get("log_id")

            if not log_id:
                print(
                    "⚠️ Evento de bloqueio sem log_id."
                )
                continue

            details = get_block_log_details(
                log_id
            )

            if details is None:
                continue

            if details.get("type") != "block":
                continue

            action = (
                details.get("action")
                or
                change.get("log_action")
            )

            if action not in ("block", "reblock"):
                continue

            target = extract_block_target(
                details.get("title")
                or change.get("title")
                or ""
            )

            expiry_at = block_expiry_timestamp(
                details,
                change
            )

            scheduled = False

            # Apenas contas registradas. IPs/faixas e bloqueios indefinidos
            # ficam fora da automação.
            if (
                target
                and target != "Desconhecido"
                and not is_ip_address(target)
                and expiry_at is not None
            ):
                canonical_target = normalize_username(target)

                if canonical_target:
                    scheduled = schedule_post_block_observation(
                        canonical_target,
                        expiry_at
                    )

            details["_post_block_observation_scheduled"] = scheduled

            record_community_event(
                "block",
                actor=details.get("user"),
                title=target,
                timestamp=parse_mediawiki_timestamp(details.get("timestamp")) or time.time(),
                revision_id=details.get("logid") or log_id,
                metadata={"action": action},
            )

            telegram_queue.put(
                {
                    "message": format_block_message(
                        details,
                        change
                    ),
                    "title": "Registro de bloqueio",
                    "parse_mode": "HTML",
                }
            )

            print(
                "🔒 Bloqueio detectado:",
                details.get("title")
            )

        except Exception as e:
            print(
                "❌ Erro no monitor de bloqueios:",
                safe_exception(e)
            )

        finally:
            block_queue.task_done()


# =========================================================
# PROTEÇÃO DE PÁGINAS
# =========================================================

PROTECTION_LEVEL_NAMES = {
    "all": "todos os usuários",
    "autoconfirmed": "autoconfirmados",
    "confirmed": "confirmados",
    "extendedconfirmed": "autoconfirmados estendidos",
    "autoreviewer": "autorrevisores",
    "autoreview": "autorrevisores",
    "autopatrolled": "autorrevisores",
    "autoreviewers": "autorrevisores",
    "rollbacker": "reversores",
    "eliminator": "eliminadores",
    "templateeditor": "editores de predefinições",
    "sysop": "administradores",
}

PROTECTION_TYPE_NAMES = {
    "edit": "Edição",
    "move": "Movimentação",
    "create": "Criação",
    "upload": "Envio de arquivo",
}


def get_protection_log_details(log_id):
    """Busca o evento exato no registro de proteção."""
    try:
        response = requests.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "list": "logevents",
                "leids": log_id,
                "leprop": (
                    "ids|title|type|user|"
                    "timestamp|comment|details"
                ),
            },
            headers=HEADERS,
            timeout=20,
        )
        response.raise_for_status()
        events = (
            response.json()
            .get("query", {})
            .get("logevents", [])
        )
        return events[0] if events else None
    except Exception as e:
        print(
            "⚠️ Erro ao obter detalhes da proteção:",
            log_id,
            safe_exception(e),
        )
        return None


def general_protection_log_url():
    return (
        "https://pt.wikipedia.org/w/index.php"
        "?title=Special:Log&type=protect"
    )


def format_protection_burst_message():
    url = general_protection_log_url()
    return (
        "⚠️ <b>Mais de 5 proteções no mesmo minuto</b>\n\n"
        "Mais de 5 proteções ou alterações de proteção foram "
        "efetuadas neste minuto. Para evitar flooding, os alertas "
        "individuais adicionais foram suprimidos.\n\n"
        f'🔗 <a href="{html.escape(url, quote=True)}">Ver registro de proteções</a>'
    )


def handle_protection_event(change):
    """Aplica anti-flood antes de consultar detalhes do registro.

    Os cinco primeiros eventos do minuto são processados normalmente.
    O sexto gera um único resumo, e o sexto e os seguintes não entram
    na fila nem provocam consulta adicional a list=logevents.
    """
    now = time.time()
    minute_bucket = int(now // 60)
    send_summary = False
    allow_individual = False

    with protection_rate_lock:
        if protection_rate_state["minute_bucket"] != minute_bucket:
            protection_rate_state["minute_bucket"] = minute_bucket
            protection_rate_state["count"] = 0
            protection_rate_state["summary_sent"] = False

        protection_rate_state["count"] += 1
        count = protection_rate_state["count"]

        if count <= MAX_PROTECTION_ALERTS_PER_MINUTE:
            allow_individual = True
        elif not protection_rate_state["summary_sent"]:
            protection_rate_state["summary_sent"] = True
            send_summary = True

    if allow_individual:
        protection_queue.put(change)
        print(
            "🛡️ Evento de proteção aceito:",
            change.get("title"),
            "| minuto:", minute_bucket,
            "| posição:", count,
        )
        return

    if send_summary:
        telegram_queue.put({
            "message": format_protection_burst_message(),
            "title": "Muitas proteções",
            "parse_mode": "HTML",
        })
        print(
            "⚠️ Mais de 5 proteções no mesmo minuto; "
            "alertas individuais adicionais suprimidos."
        )
    else:
        print(
            "⏭️ Proteção suprimida por limite anti-flood:",
            change.get("title"),
            "| posição:", count,
        )


def protection_log_url(title):
    encoded_title = quote(str(title or "").replace(" ", "_"), safe="")
    return (
        "https://pt.wikipedia.org/w/index.php"
        "?title=Special:Log&type=protect"
        f"&page={encoded_title}"
    )


def protection_level_name(level):
    raw = str(level or "").strip()
    if not raw:
        return "nível não informado"
    return PROTECTION_LEVEL_NAMES.get(raw, raw)


def protection_type_name(kind):
    raw = str(kind or "").strip()
    if not raw:
        return "Proteção"
    return PROTECTION_TYPE_NAMES.get(raw, raw.capitalize())


def get_protection_details(event, fallback_change=None):
    """Extrai os níveis de proteção no formato atual da API.

    A Action API normalmente devolve params.details como uma lista de
    {type, level, expiry}. Também aceitamos o mesmo formato vindo do
    EventStreams como fallback para tolerar falhas na consulta adicional.
    """
    sources = [event]
    if fallback_change:
        sources.append(fallback_change)

    for source in sources:
        if not isinstance(source, dict):
            continue

        params = source.get("params")
        if not isinstance(params, dict):
            params = source.get("log_params")
        if not isinstance(params, dict):
            params = {}

        details = params.get("details")
        if details is None:
            details = source.get("details")

        if isinstance(details, list):
            result = []
            for item in details:
                if not isinstance(item, dict):
                    continue
                level = item.get("level")
                # Nível "all" significa sem restrição para aquela ação;
                # não o apresentamos como uma proteção ativa.
                if str(level or "").strip().lower() == "all":
                    continue
                result.append({
                    "type": item.get("type"),
                    "level": level,
                    "expiry": item.get("expiry"),
                })
            if result:
                return result

    return []


def protection_duration(expiry, timestamp=None):
    if expiry is None or str(expiry).strip() == "":
        return "não informada"
    return duration_from_expiry(expiry, timestamp)


def format_protection_message(event, change):
    title = str(
        event.get("title")
        or change.get("title")
        or "Página não informada"
    )
    protector = str(
        event.get("user")
        or change.get("user")
        or "Não informado"
    )
    reason = str(
        event.get("comment")
        or change.get("comment")
        or "Motivo não informado"
    )
    action = str(
        event.get("action")
        or change.get("log_action")
        or "protect"
    )
    timestamp = event.get("timestamp") or change.get("timestamp")
    details = get_protection_details(event, change)

    heading = (
        "🛡️ Proteção de página alterada"
        if action == "modify"
        else "🛡️ Página protegida"
    )

    lines = [
        heading,
        "",
        (
            f'📝 <a href="{html.escape(protection_log_url(title), quote=True)}">'
            f"{html.escape(title)}</a>"
        ),
        f"🛡 Administrador: {html.escape(protector)}",
        f"📌 Motivo: {html.escape(reason)}",
    ]

    if details:
        lines.extend(["", "🔐 Proteção:"])
        for detail in details:
            kind = protection_type_name(detail.get("type"))
            level = protection_level_name(detail.get("level"))
            duration = protection_duration(
                detail.get("expiry"),
                timestamp,
            )
            lines.append(
                f"• {html.escape(kind)}: "
                f"{html.escape(level)} — "
                f"{html.escape(duration)}"
            )
    else:
        # Não inventa nível/duração quando a API não os forneceu.
        lines.extend([
            "",
            "🔐 Nível/duração: não informados pela API",
        ])

    return "\n".join(lines)


def protection_worker():
    """Publica apenas proteções/alterações de proteção.

    Estes alertas são independentes de posted_edits. Em particular, uma
    proteção da mesma página de um alerta pendente NÃO altera status,
    patrulhamento, reversão, eliminação ou a lista de pendências.
    """
    print("✅ Monitor de proteção de páginas iniciado.")

    while True:
        change = protection_queue.get()
        try:
            log_id = change.get("log_id")
            if not log_id:
                print("⚠️ Evento de proteção sem log_id.")
                continue

            details = get_protection_log_details(log_id)
            if details is None:
                # Sem detalhes confiáveis, não publicamos uma mensagem
                # incompleta nem tentamos inferir níveis de proteção.
                continue

            if details.get("type") != "protect":
                continue

            action = (
                details.get("action")
                or change.get("log_action")
            )

            # Exclui explicitamente desproteções. "protect" cria proteção
            # e "modify" altera uma proteção que continua ativa.
            if action not in ("protect", "modify"):
                continue

            record_community_event(
                "protect",
                actor=details.get("user"),
                title=details.get("title") or change.get("title"),
                timestamp=parse_mediawiki_timestamp(details.get("timestamp")) or time.time(),
                revision_id=details.get("logid") or log_id,
                metadata={"action": action},
            )

            telegram_queue.put({
                "message": format_protection_message(details, change),
                "title": "Registro de proteção",
                "parse_mode": "HTML",
            })

            print(
                "🛡️ Proteção detectada:",
                details.get("title"),
                "| ação:",
                action,
            )

        except Exception as e:
            print(
                "❌ Erro no monitor de proteção:",
                safe_exception(e),
            )
        finally:
            protection_queue.task_done()


# =========================================================
# DIFF / REVERT RISK / HEURÍSTICAS
# =========================================================

def clean_html(text):
    if not text:
        return ""

    text = re.sub(
        r"<[^>]+>",
        " ",
        text
    )

    text = html.unescape(text)
    text = re.sub(r"\s+", " ", text)

    return text.strip()


def get_new_revision_content(revision_id):
    """Obtém o conteúdo de uma revisão que criou uma página."""
    try:
        response = requests.get(
            WIKIPEDIA_API,
            params={
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "prop": "revisions",
                "revids": revision_id,
                "rvprop": "content",
                "rvslots": "main",
            },
            headers=HEADERS,
            timeout=30
        )
        response.raise_for_status()
        pages = response.json().get("query", {}).get("pages", [])
        if not pages:
            return {"added": "", "removed": ""}
        revisions = pages[0].get("revisions", [])
        if not revisions:
            return {"added": "", "removed": ""}
        slots = revisions[0].get("slots", {})
        content = slots.get("main", {}).get("content", "")
        return {
            "added": (content or "")[:MAX_DIFF_CHARS],
            "removed": "",
        }
    except Exception as e:
        print(
            "⚠️ Erro ao obter conteúdo da página nova:",
            safe_exception(e)
        )
        return {"added": "", "removed": ""}


def _revision_content_for_diff(revision_id, *, missing=""):
    """Obtém wikitext de uma revisão para fallback da comparação."""
    response = requests.get(WIKIPEDIA_API, params={"action":"query","format":"json","formatversion":2,"prop":"revisions","revids":int(revision_id),"rvprop":"content","rvslots":"main"}, headers=HEADERS, timeout=30)
    response.raise_for_status()
    pages = response.json().get("query", {}).get("pages", [])
    revisions = pages[0].get("revisions", []) if pages else []
    content = revisions[0].get("slots", {}).get("main", {}).get("content") if revisions else None
    return content if isinstance(content, str) else missing


def _content_diff_fallback(old_revision, new_revision):
    """Reconstrói trechos adicionados/removidos quando o HTML de compare muda."""
    try:
        old_text = _revision_content_for_diff(old_revision); new_text = _revision_content_for_diff(new_revision)
        old_lines, new_lines = old_text.splitlines(), new_text.splitlines()
        matcher = difflib.SequenceMatcher(None, old_lines, new_lines, autojunk=False)
        removed, added = [], []
        for tag, i1, i2, j1, j2 in matcher.get_opcodes():
            if tag in ("delete", "replace"): removed.extend(old_lines[i1:i2])
            if tag in ("insert", "replace"): added.extend(new_lines[j1:j2])
        added_text = "\n".join(added)[:MAX_DIFF_CHARS]; removed_text = "\n".join(removed)[:MAX_DIFF_CHARS]
        print("🧩 Diff reconstruído pelo conteúdo das revisões:", old_revision, "→", new_revision, "| adicionados:", len(added_text), "| removidos:", len(removed_text))
        return {"added":added_text,"removed":removed_text,"has_diff_cells":bool(added_text or removed_text),"whitespace_changed":bool(added_text or removed_text) and added_text == removed_text}
    except Exception as exc:
        print("⚠️ Falha ao reconstruir diff pelo conteúdo:", old_revision, "→", new_revision, "|", safe_exception(exc))
        return {"added":"","removed":"","has_diff_cells":False,"whitespace_changed":False}


def get_revision_diff(old_revision, new_revision):
    try:
        response = requests.get(WIKIPEDIA_API, params={"action":"compare","format":"json","formatversion":2,"fromrev":old_revision,"torev":new_revision,"prop":"diff"}, headers=HEADERS, timeout=30)
        response.raise_for_status()
        diff_html = response.json().get("compare", {}).get("body", "") or ""
        added_matches = re.findall(r"<td\b[^>]*class=[\"'][^\"']*\bdiff-addedline\b[^\"']*[\"'][^>]*>(.*?)</td>", diff_html, flags=re.I|re.S)
        removed_matches = re.findall(r"<td\b[^>]*class=[\"'][^\"']*\bdiff-deletedline\b[^\"']*[\"'][^>]*>(.*?)</td>", diff_html, flags=re.I|re.S)
        added = "\n".join(clean_html(x) for x in added_matches); removed = "\n".join(clean_html(x) for x in removed_matches)
        if added_matches or removed_matches:
            return {"added":added[:MAX_DIFF_CHARS],"removed":removed[:MAX_DIFF_CHARS],"has_diff_cells":True,"whitespace_changed":added == removed}
        print("⚠️ Compare sem células de diff reconhecíveis; usando fallback:", old_revision, "→", new_revision, "| html:", len(diff_html))
        return _content_diff_fallback(old_revision, new_revision)
    except Exception as exc:
        print("⚠️ Erro na API compare; usando fallback:", old_revision, "→", new_revision, "|", safe_exception(exc))
        return _content_diff_fallback(old_revision, new_revision)


def get_revert_risk(revision_id):
    """Retorna probabilidade ou None; nunca interpreta ausência de score como zero."""
    try:
        # bool é subtipo de int em Python, mas não é identificador de revisão.
        if isinstance(revision_id, bool):
            raise ValueError("rev_id booleano")
        rev_id = int(revision_id)
        if rev_id <= 0:
            raise ValueError("rev_id não positivo")
    except (TypeError, ValueError, OverflowError) as exc:
        print("⚠️ Lift Wing: revisão inválida:", repr(revision_id), safe_exception(exc))
        return None

    try:
        response = requests.post(
            REVERT_RISK_API,
            headers={**HEADERS, "Content-Type": "application/json"},
            json={"rev_id": rev_id, "lang": "pt"},
            timeout=30,
        )
        if response.status_code == 422:
            # Não repetir automaticamente: a resposta explica a revisão rejeitada.
            # Não registrar cabeçalhos de autenticação ou tokens.
            detail = (response.text or "").replace("\r", " ").replace("\n", " ")[:600]
            print(f"⚠️ Lift Wing HTTP 422 rev_id={rev_id} lang=pt resposta={detail!r}")
            return None
        if response.status_code == 429:
            record_status_operation("analysis_error", "Limite de requisições do Revert Risk atingido")
            print(f"⚠️ Rate limit Lift Wing rev_id={rev_id}.")
            return None
        response.raise_for_status()
        probability = response.json().get("output", {}).get("probabilities", {}).get("true")
        if probability is None:
            print(f"⚠️ Lift Wing sem probabilidade rev_id={rev_id}.")
            return None
        score = float(probability)
        if not 0.0 <= score <= 1.0:
            print(f"⚠️ Lift Wing probabilidade fora do intervalo rev_id={rev_id}.")
            return None
        return score
    except Exception as exc:
        record_status_operation("analysis_error", "Falha na consulta ao Revert Risk")
        print(f"⚠️ Erro Lift Wing rev_id={rev_id}:", safe_exception(exc))
        return None


def _cope_b_retry_delay(response):
    """Retorna o Retry-After da Zentropi; usa espera progressiva se ausente."""
    from email.utils import parsedate_to_datetime
    global _cope_b_consecutive_429s
    _cope_b_consecutive_429s += 1
    retry_after = (getattr(response, "headers", {}) or {}).get("Retry-After", "")
    try:
        return max(0.0, float(retry_after))
    except (TypeError, ValueError):
        try:
            retry_date = parsedate_to_datetime(retry_after)
            if retry_date.tzinfo is None:
                retry_date = retry_date.replace(tzinfo=timezone.utc)
            return max(0.0, (retry_date - datetime.now(timezone.utc)).total_seconds())
        except (TypeError, ValueError, OverflowError):
            return min(900.0, 30.0 * (2 ** min(_cope_b_consecutive_429s - 1, 5)))


def get_cope_b_assessment(change, diff):
    """Consulta CoPE-B para informação paralela; falhas nunca afetam o alerta."""
    global _cope_b_retry_after_until, _cope_b_consecutive_429s
    if not COPE_B_API_KEY:
        return None

    revision_id = (change.get("revision") or {}).get("new")
    with _cope_b_call_lock:
        remaining = _cope_b_retry_after_until - time.time()
    if remaining > 0:
        print(f"ℹ️ CoPE-B em pausa após HTTP 429 por mais {remaining:.0f}s; alerta Telegram segue normalmente.")
        return None

    added = str((diff or {}).get("added") or "")[:MAX_DIFF_CHARS]
    removed = str((diff or {}).get("removed") or "")[:MAX_DIFF_CHARS]
    content = (
        f"Título da página: {change.get('title') or ''}\n"
        f"Resumo da edição: {change.get('comment') or ''}\n\n"
        f"TRECHO ADICIONADO:\n{added or '[nenhum]'}\n\n"
        f"TRECHO REMOVIDO:\n{removed or '[nenhum]'}"
    )[:2 * MAX_DIFF_CHARS + 1000]

    # Quando há um labeler salvo, fixa a versão escolhida pelo usuário.
    # Se apenas um dos IDs estiver configurado, ignora o CoPE-B para evitar
    # avaliar com uma configuração diferente da pretendida.
    has_labeler_id = bool(COPE_B_LABELER_ID)
    has_version_id = bool(COPE_B_LABELER_VERSION_ID)
    if has_labeler_id != has_version_id:
        print(
            f"⚠️ CoPE-B sem consulta rev_id={revision_id}: "
            "configure juntos COPE_B_LABELER_ID e COPE_B_LABELER_VERSION_ID."
        )
        return None

    request_payload = {"content_text": content}
    if has_labeler_id:
        request_payload.update({
            "labeler_id": COPE_B_LABELER_ID,
            "labeler_version_id": COPE_B_LABELER_VERSION_ID,
        })
    else:
        # Compatibilidade: sem IDs, usa a política inline original do piloto.
        request_payload.update({
            "criteria_text": COPE_B_VANDALISM_POLICY,
            "model": "cope-b-a4b",
        })

    try:
        response = requests.post(
            COPE_B_API,
            headers={
                **HEADERS,
                "Authorization": f"Bearer {COPE_B_API_KEY}",
                "Content-Type": "application/json",
            },
            json=request_payload,
            timeout=(3.05, 6),
        )
        if response.status_code == 429:
            record_status_operation("analysis_error", "Limite de requisições do CoPE-B atingido")
            delay = _cope_b_retry_delay(response)
            with _cope_b_call_lock:
                _cope_b_retry_after_until = max(_cope_b_retry_after_until, time.time() + delay)
            print(f"⚠️ CoPE-B HTTP 429 rev_id={revision_id}; próxima consulta após {delay:.0f}s. Alerta Telegram segue normalmente.")
            return None
        response.raise_for_status()
        _cope_b_consecutive_429s = 0
        payload = response.json()
        label = str(payload.get("label", "")).strip()
        confidence = float(payload.get("confidence"))
        if label not in ("0", "1") or not 0.5 <= confidence <= 1.0:
            print(f"⚠️ CoPE-B resposta inválida rev_id={revision_id}.")
            return None
        result = {
            "label": label,
            "confidence": confidence,
            "compute_time": payload.get("compute_time"),
            "labeler_id": COPE_B_LABELER_ID or None,
            "labeler_version_id": COPE_B_LABELER_VERSION_ID or None,
        }
        print(
            f"🧪 CoPE-B rev_id={revision_id}: "
            f"{'positivo' if label == '1' else 'negativo'} "
            f"(confiança {confidence:.0%})."
        )
        return result
    except Exception as exc:
        # Não registrar o corpo enviado, cabeçalhos ou a chave da API.
        record_status_operation("analysis_error", "Falha na consulta ao CoPE-B")
        print(f"⚠️ Erro CoPE-B rev_id={revision_id}:", safe_exception(exc))
        return None


BAD_WORDS = [
    "merda",
    "porra",
    "caralho",
    "bosta",
    "foda-se",
    "fdp",
    "idiota",
    "imbecil",
    "otário",
    "otario",
    "vagabundo",
]


def profanity_score(text):
    text = text.lower()

    count = sum(
        1
        for word in BAD_WORDS
        if word in text
    )

    if count >= 3:
        return 1.0
    if count == 2:
        return 0.90
    if count == 1:
        return 0.75
    return 0.0


def repetition_score(text):
    """Detecta repetição na prosa, ignorando sintaxe comum do wikitext."""
    if not text:
        return 0.0
    value = str(text)
    value = re.sub(r"<!--.*?-->", " ", value, flags=re.S)
    value = re.sub(r"<ref\b[^>]*>.*?</ref>", " ", value, flags=re.I | re.S)
    # Nomes de arquivos e legendas de imagens são dados de mídia, não repetição
    # da prosa; nomes podem conter letras ou números duplicados legitimamente.
    value = re.sub(
        r"\[\[(?:Ficheiro|Imagem|Image|File):[^\]]+\]\]", " ", value,
        flags=re.I,
    )
    value = re.sub(r"<[^>]+>", " ", value)
    for _ in range(4):
        value = re.sub(r"\{\{[^{}]*\}\}", " ", value)
    value = re.sub(r"\[\[([^\]]+)\]\]", lambda match: match.group(1).split("|")[-1], value)
    value = re.sub(r"\[(?:https?://\S+\s+)?([^\]]+)\]", r"\1", value)
    value = re.sub(r"'{2,}|={2,}", " ", value)
    value = re.sub(r"(?m)^\s*[*#:;|!-]+\s*", " ", value)
    value = re.sub(r"[\[\]{}<>|]", " ", value)
    value = re.sub(r"\s+", " ", value).strip().lower()
    patterns = [r"(.)\1{8,}", r"[!?]{8,}", r"\b(\w{2,5})\1{4,}\b", r"(ha){6,}", r"(kk){4,}"]
    return 0.95 if any(re.search(pattern, value) for pattern in patterns) else 0.0

def destructive_score(added, removed):
    added_len = len(added.strip())
    removed_len = len(removed.strip())

    if removed_len > 1500 and added_len < 100:
        return 0.95

    if removed_len > 700 and added_len < 60:
        return 0.85

    if removed_len > 300 and added_len < 20:
        return 0.75

    return 0.0


def nonsense_score(text):
    text = text.strip()

    if not text:
        return 0.0

    if len(text) >= 10:
        alphabetic = sum(
            1
            for character in text
            if character.isalpha()
        )

        ratio = alphabetic / len(text)

        if ratio < 0.25:
            return 0.80

    return 0.0


def normalized_diff_lines(value):
    lines = []
    for raw in str(value or "").splitlines():
        line = re.sub(r"\s+", " ", raw).strip()
        if line:
            lines.append(line)
    return lines


# Calibração conservadora: mudanças cosméticas e tradução de datas em fontes.
# Nenhuma destas regras modifica a previsão original do modelo Revert Risk.
_REFERENCE_MONTHS = {
    "january": 1, "february": 2, "march": 3, "april": 4, "may": 5,
    "june": 6, "july": 7, "august": 8, "september": 9,
    "october": 10, "november": 11, "december": 12,
    "janeiro": 1, "fevereiro": 2, "março": 3, "marco": 3,
    "abril": 4, "maio": 5, "junho": 6, "julho": 7, "agosto": 8,
    "setembro": 9, "outubro": 10, "novembro": 11, "dezembro": 12,
}


def _canonical_reference_dates(text):
    """Substitui SOMENTE datas de acesso e datas bibliográficas válidas."""
    text = str(text or "")
    found = []

    def canonical(year, month, day):
        try:
            return datetime(int(year), int(month), int(day)).strftime("%Y-%m-%d")
        except (ValueError, TypeError):
            return None

    def access_iso(match):
        date = canonical(match.group(1), match.group(2), match.group(3))
        if date is None:
            return match.group(0)
        found.append(("access", date))
        return "__ACCESS_DATE_" + date + "__"

    def access_br(match):
        date = canonical(match.group(3), match.group(2), match.group(1))
        if date is None:
            return match.group(0)
        found.append(("access", date))
        return "__ACCESS_DATE_" + date + "__"

    text = re.sub(r"\bRetrieved\s+(\d{4})-(\d{1,2})-(\d{1,2})\b", access_iso, text, flags=re.I)
    text = re.sub(r"\bAcessad[oa]\s+em\s+(\d{1,2})/(\d{1,2})/(\d{4})\b", access_br, text, flags=re.I)

    def textual_date(match):
        first, month_name, year = match.group(1), match.group(2), match.group(3)
        date = canonical(year, _REFERENCE_MONTHS[month_name.casefold()], first)
        if date is None:
            return match.group(0)
        found.append(("bibliographic", date))
        return "__BIB_DATE_" + date + "__"

    months = "|".join(sorted(map(re.escape, _REFERENCE_MONTHS), key=len, reverse=True))
    # Datas textuais: "July 15, 2014" ou "15 de julho de 2014".
    def english_date(match):
        date = canonical(match.group(3), _REFERENCE_MONTHS[match.group(1).casefold()], match.group(2))
        if date is None:
            return match.group(0)
        found.append(("bibliographic", date))
        return "__BIB_DATE_" + date + "__"

    text = re.sub(rf"\b({months})\s+(\d{{1,2}}),?\s+(\d{{4}})\b", english_date, text, flags=re.I)
    text = re.sub(rf"\b(\d{{1,2}})\s+de\s+({months})\s+de\s+(\d{{4}})\b", textual_date, text, flags=re.I)
    return text, found


def reference_date_priority_adjustment(diff):
    """Desconto apenas se TODAS as mudanças forem traduções de datas equivalentes.

    Exige evidência bibliográfica, datas válidas e ao menos uma data traduzida;
    datas alteradas, remoção de fontes e alterações adicionais não se beneficiam.
    """
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > MAX_DIFF_CHARS:
        return None
    old_canonical, old_dates = _canonical_reference_dates(old)
    new_canonical, new_dates = _canonical_reference_dates(new)
    if not old_dates or not new_dates or old == new or old_dates != new_dates:
        return None
    if not any(kind == "access" for kind, _ in old_dates + new_dates):
        return None
    if not (re.search(r"<ref\b|\{\{\s*(?:citar|cite|refer[êe]ncia)", old + new, re.I)
            or re.search(r"\b(?:Retrieved|Acessad[oa]\s+em)\b", old + new, re.I)):
        return None
    # Só tolera espaços adjacentes aos marcadores de datas, não reescreve prosa.
    def compact(value):
        return re.sub(r"\s+", " ", value).strip()
    if compact(old_canonical) != compact(new_canonical):
        return None
    return {"factor": 0.55, "reason": "tradução de datas equivalentes em referência; conteúdo preservado"}


def routine_formatting_only(diff):
    """Reconhece alterações completas limitadas a links simples ou separadores."""
    from collections import Counter

    old = str(diff.get("removed") or "")
    new = str(diff.get("added") or "")
    if not old or not new or max(len(old), len(new)) >= MAX_DIFF_CHARS:
        return None
    before = normalized_diff_lines(old)
    after = normalized_diff_lines(new)
    if len(before) != len(after) or before == after:
        return None

    wikilink = re.compile(r"\[\[([^\[\]\n]+)\]\]")
    bullet = re.compile(r"(\]\])\s*[•·]\s*(?=\[\[)")
    kinds = set()
    for old_line, new_line in zip(before, after):
        if old_line == new_line:
            continue
        if re.match(r"^\|\s*[\w -]+\s*=", old_line):
            without_bullets = lambda line: bullet.sub(r"\1 ", line)
            if without_bullets(old_line) == without_bullets(new_line):
                kinds.add("separadores entre itens de campo de predefinição")
                continue

        # Evita interpretar sintaxe em campos de predefinição como prosa.
        if old_line.startswith(("|", "!", "{", "}", "<", "#")):
            return None
        existing = Counter(match.group() for match in wikilink.finditer(old_line))

        def plain_text(match):
            link = match.group()
            if existing[link]:
                existing[link] -= 1
                return link
            label = match.group(1).strip()
            if not re.fullmatch(r"[\w][\w .,'’()–-]{0,119}", label) or "_" in label:
                return link
            prefix = new_line[:match.start()]
            suffix = new_line[match.end():]
            if (prefix.count("{{") != prefix.count("}}")
                    or prefix.count("<") != prefix.count(">")
                    or len(re.findall(r"<ref\b[^>]*(?<!/)>", prefix, re.I))
                    != len(re.findall(r"</ref\s*>", prefix, re.I))
                    or re.search(r"\w$", prefix) or re.match(r"\w", suffix)):
                return link
            return label

        restored = " ".join(wikilink.sub(plain_text, new_line).split())
        if restored != old_line or any(existing.values()):
            return None
        kinds.add("adição de links internos ao texto existente")
    return ", ".join(sorted(kinds))


def short_prose_rewording_adjustment(diff):
    """Mede os trechos substituídos mesmo quando o compare devolve a linha inteira."""
    old = normalized_diff_lines(diff.get("removed", ""))
    new = normalized_diff_lines(diff.get("added", ""))
    if len(old) != 1 or len(new) != 1 or max(len(old[0]), len(new[0])) >= MAX_DIFF_CHARS:
        return None
    if old[0].startswith(("|", "!", "{", "}", "<", "=")):
        return None
    tokens = re.compile(r"\[\[[^\[\]]*\]\]|\{\{[^{}]*\}\}|<[^>]*>|https?://\S+|\w+|[^\w\s]")
    before = tokens.findall(old[0])
    after = tokens.findall(new[0])
    matcher = difflib.SequenceMatcher(None, before, after, autojunk=False)
    edits = [(before[i:j], after[k:l]) for tag, i, j, k, l in matcher.get_opcodes() if tag != "equal"]
    old_words = [word for left, _ in edits for word in left]
    new_words = [word for _, right in edits for word in right]
    if not (1 <= len(old_words) <= 4 and 1 <= len(new_words) <= 6
            and len(edits) <= 3 and matcher.ratio() >= 0.87):
        return None
    if any(not word.isalpha() or not word.islower() for word in old_words + new_words):
        return None
    changed = " ".join(old_words + new_words)
    if re.search(r"\b(?:não|nao|nunca|jamais|sem|nenhum[ao]?|nem|compre|clique)\b", changed):
        return None
    if profanity_score(" ".join(new_words)):
        return None
    return {"factor": 0.50, "reason": "reformulação curta em prosa com contexto preservado"}


def isolated_wikilink_priority_adjustment(diff):
    """Desconto apenas para envolver texto existente em um wikilink simples."""
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or len(old) > MAX_DIFF_CHARS or len(new) > MAX_DIFF_CHARS:
        return None
    # Apenas um wikilink novo, sem âncoras, pipes, namespaces ou alteração de texto.
    matches = list(re.finditer(r"\[\[([^\[\]\n|#:{}<>]{3,100})\]\]", new))
    if len(matches) != 1 or "[[" in old or "]]" in old:
        return None
    target = matches[0].group(1)
    if not target.strip() or target != target.strip() or ":" in target:
        return None
    restored = new[:matches[0].start()] + target + new[matches[0].end():]
    if restored != old:
        return None
    return {"factor": 0.55, "reason": "inclusão isolada de link interno; texto preservado"}


def wikilink_removal_priority_adjustment(diff):
    """Reconhece [[X]] -> X quando o texto visível é literalmente preservado."""
    old = "\n".join(normalized_diff_lines(diff.get("removed", "")))
    new = "\n".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 1200:
        return None
    matches = list(re.finditer(r"\[\[([^\[\]\n|#:{}<>]{2,120})\]\]", old))
    if len(matches) != 1:
        return None
    m = matches[0]
    target = m.group(1).strip()
    restored = old[:m.start()] + target + old[m.end():]
    if restored != new:
        return None
    return {"factor": 0.45, "reason": "remoção isolada de wikilink; texto visível preservado"}


def infobox_media_priority_adjustment(diff):
    """Reduz risco em inclusão ou troca isolada e plausível de imagem na infobox."""
    old_lines = normalized_diff_lines(diff.get("removed", ""))
    new_lines = normalized_diff_lines(diff.get("added", ""))
    if not new_lines or max(len(old_lines), len(new_lines)) > 6:
        return None
    pattern = re.compile(r"^\|\s*(imagem|image|foto)\d*\s*=\s*(.*?)\s*$", re.I)
    def parse_media(lines):
        result = []
        for line in lines:
            match = pattern.match(line)
            if not match:
                return None
            result.append((match.group(1).casefold(), match.group(2).strip()))
        return result
    old_media = parse_media(old_lines) if old_lines else []
    new_media = parse_media(new_lines)
    if old_media is None or new_media is None or not new_media:
        return None
    if old_media and (
        len(old_media) != len(new_media)
        or [key for key, _ in old_media] != [key for key, _ in new_media]
    ):
        return None
    values = [value for _, value in new_media]
    # Nomes repetidos de arquivos são usuais; conteúdo ofensivo não recebe redutor.
    if any(profanity_score(value) >= 0.75 for value in values):
        return None
    if not all(re.search(r"\.(?:jpe?g|png|svg|webp|gif|tiff?)\s*$", value, re.I)
               for value in values):
        return None
    reason = (
        "troca plausível de imagem em parâmetro de infobox"
        if old_media and all(value for _, value in old_media)
        else "inclusão plausível de mídia em parâmetro de infobox"
    )
    return {"factor": 0.25, "reason": reason}


def routine_media_priority_adjustment(diff):
    """Reconhece inclusão, remoção ou troca isolada de uma imagem comum."""
    old = str(diff.get("removed") or "")
    new = str(diff.get("added") or "")
    if not new or max(len(old), len(new)) > MAX_DIFF_CHARS:
        return None
    pattern = re.compile(
        r"\[\[(?:Ficheiro|Imagem|Image|File):([^\]\n]+)\]\]", re.I
    )
    old_items = list(pattern.finditer(old))
    new_items = list(pattern.finditer(new))
    if not new_items or len(old_items) > 1 or len(new_items) > 1:
        return None

    def image_is_plausible(match):
        raw = match.group(1).strip()
        filename = raw.split("|", 1)[0].strip()
        if not re.search(r"\.(?:jpe?g|png|svg|webp|gif|tiff?|avif)\s*$", filename, re.I):
            return False
        # Ofensas no nome/legenda continuam sendo sinal; duplicações no nome não.
        return profanity_score(raw) < 0.75

    if not all(image_is_plausible(item) for item in old_items + new_items):
        return None

    def without_images(value):
        value = pattern.sub(" ", value)
        return re.sub(r"\s+", " ", value).strip()

    if without_images(old) != without_images(new):
        return None
    if old_items and new_items:
        reason = "troca isolada de imagem com nome/legenda plausíveis"
    elif new_items:
        reason = "inclusão isolada de imagem com nome/legenda plausíveis"
    else:
        reason = "remoção isolada de imagem sem alteração da prosa"
    return {"factor": 0.25, "reason": reason}

def template_reformat_priority_adjustment(diff):
    """Detecta redistribuição de parâmetros = valor sem mudança semântica."""
    old = "\n".join(normalized_diff_lines(diff.get("removed", "")))
    new = "\n".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 3500:
        return None
    def pairs(text):
        # captura vários parâmetros mesmo quando estavam na mesma linha
        found = re.findall(r"\|\s*([\wÀ-ÿ][\wÀ-ÿ _-]{0,60})\s*=\s*([^|\n}]*)", text)
        return sorted((k.strip().casefold(), re.sub(r"\s+", " ", v).strip()) for k,v in found)
    a,b=pairs(old),pairs(new)
    if len(a) < 2 or a != b:
        return None
    return {"factor": 0.35, "reason": "reformatação de parâmetros de predefinição; valores preservados"}


def numeric_small_change_priority_adjustment(diff):
    """Reduz risco de uma única variação numérica pequena em contexto preservado."""
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 1200:
        return None
    nums_old=list(re.finditer(r"(?<![\w])(-?\d+(?:[.,]\d+)?)(?![\w])",old))
    nums_new=list(re.finditer(r"(?<![\w])(-?\d+(?:[.,]\d+)?)(?![\w])",new))
    if len(nums_old)!=len(nums_new) or not nums_old:
        return None
    changed=[]
    def skeleton(text, ms):
        out=[]; pos=0
        for m in ms:
            out.append(text[pos:m.start()]); out.append('<N>'); pos=m.end()
        out.append(text[pos:]); return ''.join(out)
    if skeleton(old,nums_old)!=skeleton(new,nums_new):
        return None
    for a,b in zip(nums_old,nums_new):
        if a.group(1)!=b.group(1): changed.append((a.group(1),b.group(1)))
    if len(changed)!=1:
        return None
    try:
        a=float(changed[0][0].replace(',','.')); b=float(changed[0][1].replace(',','.'))
    except ValueError: return None
    delta=abs(a-b)
    if delta == 1:
        return {"factor": 0.55, "reason": "pequena variação numérica isolada; contexto preservado"}
    magnitude=max(abs(a),abs(b),1.0)
    if delta <= 2 and delta/magnitude <= .10:
        return {"factor": 0.70, "reason": "variação numérica pequena e isolada; contexto preservado"}
    return None


def template_single_value_priority_adjustment(change, diff):
    """Calibra uma troca isolada de valor numérico ou '?' dentro de predefinição."""
    if change.get("type") == "new":
        return None
    old = "\n".join(normalized_diff_lines(diff.get("removed", "")))
    new = "\n".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 2500:
        return None
    template_pattern = re.compile(r"\{\{[^{}]*\}\}")
    old_templates = list(template_pattern.finditer(old))
    new_templates = list(template_pattern.finditer(new))
    if len(old_templates) != 1 or len(new_templates) != 1:
        return None

    def replace_template(value, match):
        return value[:match.start()] + "{{TEMPLATE_VALUE}}" + value[match.end():]

    old_match, new_match = old_templates[0], new_templates[0]
    old_template, new_template = old_match.group(0), new_match.group(0)
    if replace_template(old, old_match) != replace_template(new, new_match):
        return None
    if "|" not in old_template or "|" not in new_template:
        return None
    old_parts = old_template[2:-2].split("|")
    new_parts = new_template[2:-2].split("|")
    if len(old_parts) != len(new_parts) or old_parts[0].strip().casefold() != new_parts[0].strip().casefold():
        return None
    changed = []
    for before, after in zip(old_parts[1:], new_parts[1:]):
        if before == after:
            continue
        before_name, sep_before, before_value = before.partition("=")
        after_name, sep_after, after_value = after.partition("=")
        if sep_before or sep_after:
            if not (sep_before and sep_after and before_name.strip().casefold() == after_name.strip().casefold()):
                return None
            before, after = before_value.strip(), after_value.strip()
        else:
            before, after = before.strip(), after.strip()
        if not (before == "?" and re.fullmatch(r"\d{1,2}", after)
                or re.fullmatch(r"\d{1,2}", before) and re.fullmatch(r"\d{1,2}", after)):
            return None
        changed.append((before, after))
    if len(changed) != 1:
        return None
    if max(profanity_score(old + new), repetition_score(old + new), nonsense_score(old + new)) >= 0.75:
        return None
    factor = 0.20 if is_discussion_namespace(change) else 0.40
    return {
        "factor": factor,
        "reason": "alteração isolada de valor numérico em predefinição; sem outros sinais suspeitos",
    }


def name_substitution_priority_adjustment(diff):
    """Redutor moderado para troca lexical curta plausível, sem sinais intrínsecos de vandalismo."""
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old),len(new)) > 1000:
        return None
    import difflib
    edits=[(old[a:b],new[c:d]) for op,a,b,c,d in difflib.SequenceMatcher(None,old,new,autojunk=False).get_opcodes() if op!='equal']
    if len(edits)!=1: return None
    before,after=(x.strip() for x in edits[0])
    if not before or not after or max(len(before),len(after))>50: return None
    if not re.fullmatch(r"[A-Za-zÀ-ÿ][A-Za-zÀ-ÿ .'-]*",before) or not re.fullmatch(r"[A-Za-zÀ-ÿ][A-Za-zÀ-ÿ .'-]*",after): return None
    if max(profanity_score(after), repetition_score(after), nonsense_score(after)) >= .75: return None
    # Não tentar validar o fato; apenas reconhecer uma substituição lexical plausível.
    return {"factor": 0.80, "reason": "substituição curta por nome/termo lexicalmente plausível; fato não verificado"}


def large_constructive_addition_priority_adjustment(change, diff):
    """Grande acréscimo bem estruturado e referenciado: tamanho sozinho não vira alerta."""
    if change.get("type") == "new": return None
    added=str(diff.get("added") or ""); removed=str(diff.get("removed") or "")
    if len(added) < 700 or len(removed) > max(300, int(len(added)*.20)):
        return None
    if max(profanity_score(added), repetition_score(added), nonsense_score(added)) >= .75:
        return None
    refs=len(re.findall(r"<ref\b[^>]*>.*?</ref\s*>",added,re.I|re.S))
    cites=len(re.findall(r"\{\{\s*(?:citar|cite)\b",added,re.I))
    urls=len(re.findall(r"https?://",added,re.I))
    prose_words=len(re.findall(r"\b[A-Za-zÀ-ÿ]{3,}\b", re.sub(r"<ref\b[^>]*>.*?</ref\s*>"," ",added,flags=re.I|re.S)))
    if refs < 1 or (cites < 1 and urls < 1) or prose_words < 60:
        return None
    if re.search(r"(?:javascript:|<script\b|\b(?:compre agora|whatsapp|telegram\.me)\b)",added,re.I): return None
    return {"factor": 0.60, "reason": "grande acréscimo construtivo com prosa e fontes estruturadas"}

def template_parameter_priority_adjustment(diff):
    """Reduz prioridade para acréscimos predominantemente estruturais em predefinições."""
    removed = "\n".join(normalized_diff_lines(diff.get("removed", "")))
    added_lines = normalized_diff_lines(diff.get("added", ""))
    if removed or not added_lines or len("\n".join(added_lines)) > 2500:
        return None
    param_lines = [line for line in added_lines if re.match(r"^\|\s*[\wÀ-ÿ][\wÀ-ÿ _-]{0,60}\s*=", line)]
    if not param_lines or len(param_lines) != len(added_lines):
        return None
    joined = "\n".join(param_lines)
    if re.search(r"(?:<script\b|javascript:|\{\{\s*(?:delete|speedy|db-)\b)", joined, re.I):
        return None
    return {"factor": 0.60, "reason": "acréscimo estruturado de parâmetros de predefinição; código wiki preservado"}


def date_placeholder_priority_adjustment(diff):
    """Reconhece troca exclusiva AAAA/MM/DD -> data numérica válida em template."""
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 800:
        return None
    pattern = re.compile(r"(?P<prefix>\{\{[^{}|]{1,80}\|)AAAA\|MM\|DD(?P<suffix>[^{}]*\}\})", re.I)
    m = pattern.search(old)
    if not m:
        return None
    nm = re.search(r"(?P<prefix>\{\{[^{}|]{1,80}\|)(\d{4})\|(\d{1,2})\|(\d{1,2})(?P<suffix>[^{}]*\}\})", new, re.I)
    if not nm:
        return None
    try:
        datetime(int(nm.group(2)), int(nm.group(3)), int(nm.group(4)))
    except ValueError:
        return None
    old_norm = old[:m.start()] + m.group("prefix") + "__DATE__" + m.group("suffix") + old[m.end():]
    new_norm = new[:nm.start()] + nm.group("prefix") + "__DATE__" + nm.group("suffix") + new[nm.end():]
    if old_norm != new_norm:
        return None
    return {"factor": 0.35, "reason": "preenchimento de data em predefinição com valores numéricos válidos"}


def wikilink_disambiguation_priority_adjustment(diff):
    """Reconhece [[X]] -> [[X (qualificador)|X]], preservando o texto visível."""
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 1500:
        return None
    matches = list(re.finditer(r"\[\[([^\[\]|#]{2,120})\s+\(([^\[\]|]{1,80})\)\|([^\[\]|]{2,120})\]\]", new))
    if len(matches) != 1:
        return None
    m = matches[0]
    target_base, qualifier, label = (x.strip() for x in m.groups())
    if not qualifier or target_base != label:
        return None
    restored = new[:m.start()] + f"[[{label}]]" + new[m.end():]
    if restored != old:
        return None
    return {"factor": 0.35, "reason": "desambiguação isolada de wikilink; texto visível preservado"}


def reference_addition_priority_adjustment(diff):
    """Reduz prioridade quando a única adição material é uma referência estruturada."""
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not new or max(len(old), len(new)) > MAX_DIFF_CHARS:
        return None
    refs = list(re.finditer(r"<ref\b[^>]*>.*?</ref\s*>", new, re.I | re.S))
    if len(refs) != 1:
        return None
    ref = refs[0].group(0)
    if not re.search(r"https?://", ref, re.I) or not re.search(r"\{\{\s*(?:citar|cite)\b", ref, re.I):
        return None
    if not re.search(r"\|\s*(?:t[ií]tulo|title)\s*=", ref, re.I):
        return None
    without_ref = (new[:refs[0].start()] + new[refs[0].end():]).strip()
    if old and re.sub(r"\s+", " ", without_ref) != re.sub(r"\s+", " ", old).strip():
        return None
    if not old and without_ref:
        return None
    return {"factor": 0.40, "reason": "adição isolada de referência estruturada com citação e URL"}


def reference_template_completion_priority_adjustment(diff):
    """Reduz risco quando a mesma fonte ganha metadados em {{Citar web}}."""
    old = str(diff.get("removed") or "")
    new = str(diff.get("added") or "")
    if not old or not new or max(len(old), len(new)) > MAX_DIFF_CHARS:
        return None
    pattern = re.compile(r"\{\{\s*Citar\s+web\b([^{}]*?)\}\}", re.I | re.S)
    old_templates = list(pattern.finditer(old))
    new_templates = list(pattern.finditer(new))
    if not old_templates or len(old_templates) != len(new_templates):
        return None

    def parameters(match):
        result = {}
        for key, value in re.findall(
            r"\|\s*([^|=\n]+?)\s*=\s*([^|\n}]*)", match.group(1)
        ):
            result[key.strip().casefold()] = re.sub(r"\s+", " ", value).strip()
        return result

    allowed_new = {
        "titulo", "título", "title", "data", "date", "website", "obra",
        "publisher", "publicador", "lingua", "língua", "language",
        "acessodata", "acessadoem", "access-date", "archive-date",
        "arquivodata", "arquivadoem", "urlmorta", "dead-url",
    }
    used_new = set()
    added_metadata = False
    for old_match in old_templates:
        before = parameters(old_match)
        source_url = before.get("url")
        if not source_url:
            return None
        match_index = next((
            i for i, candidate in enumerate(new_templates)
            if i not in used_new and parameters(candidate).get("url") == source_url
        ), None)
        if match_index is None:
            return None
        used_new.add(match_index)
        after = parameters(new_templates[match_index])
        if not after.get("url") or before.get("url") != after.get("url"):
            return None
        for key, value in before.items():
            if key not in after:
                return None
            if after[key] == value:
                continue
            if key != "website":
                return None
            old_domain = re.sub(r"^www\.", "", value.casefold()).split("/", 1)[0]
            old_brand = old_domain.split(".", 1)[0]
            new_brand = re.sub(r"[^a-z0-9]", "", after[key].casefold())
            if not old_brand or old_brand not in new_brand:
                return None
        extra_keys = set(after) - set(before)
        if not extra_keys or not extra_keys.issubset(allowed_new):
            return None
        added_metadata = True

    if not added_metadata or len(used_new) != len(new_templates):
        return None

    def outer_text(value):
        value = pattern.sub("{{CITAR_WEB}}", value)
        return re.sub(r"\s+", " ", value).strip()

    if outer_text(old) != outer_text(new):
        return None
    return {
        "factor": 0.25,
        "reason": "preenchimento de metadados em referência existente; URL preservada",
    }


def reference_removal_priority_adjustment(change, diff):
    """Sinal contextual, não prova de vandalismo; só referências inteiras removidas."""
    if change.get("type") == "new":
        return None
    removed = str(diff.get("removed") or "")
    added = str(diff.get("added") or "")
    refs_removed = re.findall(r"<ref\b[^>]*>.*?</ref\s*>|<ref\b[^>]*/\s*>", removed, re.I | re.S)
    if not refs_removed:
        return None
    # Não penalizar referência movida ou substituída no mesmo diferencial.
    if re.search(r"<ref\b", added, re.I):
        return None
    # Sem sumário explicativo há suspeita adicional; sumário não garante legitimidade.
    comment = str(change.get("comment") or "").strip()
    generic = bool(re.fullmatch(r"(?:ajustes?|ediç(?:ão|ões)|edit|fix|correç(?:ão|ões)|update|atualizaç(?:ão|ões)|minor|pequena edição|/*[^*]*\*/)?[.! ]*", comment, re.I))
    if not comment or generic:
        return {"bonus": 0.12, "reason": "referência removida sem sumário explicativo; verificar fonte e contexto"}
    explanatory = bool(re.search(r"(?:refer[êe]ncia|fonte|link|url|citaç|duplicad|inválid|inval|quebrad|mort[oa]|substitu|remov|retir|desatualiz)", comment, re.I))
    if explanatory:
        return {"bonus": 0.025, "reason": "referência removida com justificativa no sumário; conferir justificativa"}
    return {"bonus": 0.08, "reason": "referência removida; sumário não explica a remoção"}


def whitespace_only_priority_adjustment(diff):
    """Confirma mudança exclusivamente de linhas vazias/espaços, sem texto removido."""
    if not diff.get("has_diff_cells"):
        return None
    old = str(diff.get("removed") or "")
    new = str(diff.get("added") or "")
    if old == new and not diff.get("whitespace_changed"):
        return None
    if re.sub(r"\s+", "", old) != re.sub(r"\s+", "", new):
        return None
    # Não remover espaços dentro de palavras ou parâmetros: apenas linhas vazias
    # e diferenças de indentação/espaçamento no começo/fim das linhas.
    old_lines = [line.strip() for line in old.splitlines() if line.strip()]
    new_lines = [line.strip() for line in new.splitlines() if line.strip()]
    if old_lines != new_lines:
        return None
    return {"factor": 0.30, "reason": "alteração exclusivamente cosmética de linhas vazias/espaçamento"}


def orthographic_priority_adjustment(diff):
    """Reduz prioridade somente para até três alterações de pontuação/acentuação.

    Exige palavras idênticas após remover apenas acentos e pontuação;
    não equipara palavras diferentes, números, negações ou conteúdo removido.
    """
    import difflib
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 2000:
        return None
    if re.search(r"\d", old + new):
        return None
    def canonical(value):
        import unicodedata
        decomposed = unicodedata.normalize("NFD", value)
        without_accents = "".join(c for c in decomposed if unicodedata.category(c) != "Mn")
        return re.sub(r"[^\w]+", " ", without_accents, flags=re.UNICODE).strip().casefold()
    if canonical(old) != canonical(new):
        return None
    edits = [(old[a:b], new[c:d]) for op, a, b, c, d in
             difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes()
             if op != "equal"]
    if not 1 <= len(edits) <= 3 or any(max(len(a), len(b)) > 3 for a, b in edits):
        return None
    return {"factor": 0.35, "reason": "ajuste mínimo de pontuação/acentuação; sem mudança de conteúdo"}


def equivalent_wikimarkup_priority_adjustment(diff):
    """Reduz prioridade só quando a mudança isolada é aspas wiki de ênfase.

    Preserva literalmente texto, links, números e demais marcações; não tenta
    inferir equivalência visual para mudanças de conteúdo ou de estilo real.
    """
    old = "\n".join(normalized_diff_lines(diff.get("removed", "")))
    new = "\n".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 500:
        return None
    # Apenas sequências de apóstrofos que representam marcação wiki (2 a 5).
    # O restante do conteúdo deve ser byte a byte idêntico, inclusive links.
    def without_emphasis(value):
        return re.sub(r"(?<!')'{2,5}(?!')", "", value)
    if old == new or without_emphasis(old) != without_emphasis(new):
        return None
    if not re.search(r"(?<!')'{2,5}(?!')", old + new):
        return None
    # Conservar apenas mudanças locais de marcação: não aceitar a remoção
    # de toda a ênfase ou mudanças que alterem o conjunto de estilos.
    def marks(value):
        return sorted(re.findall(r"(?<!')'{2,5}(?!')", value))
    if marks(old) != marks(new):
        return None
    return {"factor": 0.85, "reason": "marcação wiki de ênfase equivalente; conferir contexto"}


def minimal_text_priority_adjustment(diff):
    """Reduz prioridade para uma mudança lexical isolada de uma letra."""
    import difflib
    old = " ".join(normalized_diff_lines(diff.get("removed", "")))
    new = " ".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or len(old) > 500 or len(new) > 500:
        return None
    edits = [
        (old[a:b], new[c:d])
        for op, a, b, c, d in difflib.SequenceMatcher(
            None, old, new, autojunk=False
        ).get_opcodes()
        if op != "equal"
    ]
    if len(edits) != 1:
        return None
    before, after = edits[0]
    if max(len(before), len(after)) > 16 or any(ch.isdigit() for ch in before + after):
        return None
    if not re.fullmatch(r"[\wÀ-ÿ-]*", before) or not re.fullmatch(
        r"[\wÀ-ÿ-]*", after
    ):
        return None
    if not before and not after:
        return None
    if re.search(r"\b(?:não|nao|nunca|jamais|sem)\b", before + " " + after, re.I):
        return None
    a, b = before.casefold(), after.casefold()
    one_character_edit = False
    if a and b and a.isalpha() and b.isalpha() and min(len(a), len(b)) >= 4:
        if len(a) == len(b):
            one_character_edit = sum(x != y for x, y in zip(a, b)) == 1
        elif abs(len(a) - len(b)) == 1:
            shorter, longer = (a, b) if len(a) < len(b) else (b, a)
            one_character_edit = any(
                longer[:i] + longer[i + 1:] == shorter
                for i in range(len(longer))
            )
    if one_character_edit:
        return {
            "factor": 0.40,
            "reason": "troca isolada de uma letra entre palavras; sem outros sinais suspeitos",
        }
    return None

def children_count_priority_adjustment(change, diff):
    """Avalia apenas uma troca isolada no parâmetro numérico |filhos da infocaixa."""
    if change.get("type") == "new":
        return None
    old = "\n".join(normalized_diff_lines(diff.get("removed", "")))
    new = "\n".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or max(len(old), len(new)) > 600:
        return None
    pattern = r"(?im)(?P<prefix>^\s*\|\s*filhos\s*=\s*)(?P<number>\d{1,2})(?P<suffix>\s*$)"
    before = list(re.finditer(pattern, old))
    after = list(re.finditer(pattern, new))
    if len(before) != 1 or len(after) != 1:
        return None
    a, b = before[0], after[0]
    # A única mudança admissível é o valor numérico; outras linhas intactas.
    if old[:a.start("number")] != new[:b.start("number")]:
        return None
    if old[a.end("number"):] != new[b.end("number") :]:
        return None
    delta = int(b.group("number")) - int(a.group("number"))
    if delta == 1:
        return {"factor": 0.80, "reason": "acréscimo isolado de um filho na infocaixa; informação não verificada"}
    if delta > 1:
        return {"bonus": min(0.12, 0.04 + 0.02 * (delta - 1)),
                "reason": "aumento de vários filhos na infocaixa; verificar informação biográfica"}
    return None


def contextual_prose_addition_adjustment(change, diff):
    """Redução modesta para uma inserção curta em prosa, sem supor veracidade."""
    import difflib
    if change.get("type") == "new":
        return None
    old = "\n".join(normalized_diff_lines(diff.get("removed", "")))
    new = "\n".join(normalized_diff_lines(diff.get("added", "")))
    if not old or not new or len(old) < 70 or max(len(old), len(new)) > MAX_DIFF_CHARS:
        return None
    if re.search(r"<ref\b|\{\{|\[\[|https?://|www\.", old + new, re.I):
        return None
    edits = [(tag, i, j, k, l) for tag, i, j, k, l in
             difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes()
             if tag != "equal"]
    if len(edits) != 1 or edits[0][0] != "insert":
        return None
    _, i, j, k, l = edits[0]
    addition = new[k:l]
    if not 8 <= len(addition.strip()) <= 90 or len(addition.split()) > 16:
        return None
    # Exige prosa dentro de uma frase, não acréscimo de seção ou conteúdo isolado.
    if i < 20 or i > len(old) - 15 or not old[i - 1].isalnum() and old[i - 1] not in ' ,;:':
        return None
    if re.search(r"[<>={}\[\]{}|#@]|\b(?:não|nunca|jamais|sem)\b", addition, re.I):
        return None
    if re.search(r"(?:https?://|www\.|\b(?:compre|clique|telegram|whatsapp)\b)", addition, re.I):
        return None
    if not re.search(r"[A-Za-zÀ-ÿ]", addition):
        return None
    return {"factor": 0.85, "reason": "acréscimo curto de prosa contextual; fatos não verificados"}


def own_user_page_help_intent_adjustment(change, diff):
    """Reduz risco em autodescrição benigna de intenção de colaborar na Wiki."""
    title = str(change.get("title") or "").replace("_", " ").strip()
    user = str(change.get("user") or "").replace("_", " ").strip()
    folded_title = unicodedata.normalize("NFKD", title).encode("ascii", "ignore").decode().casefold()
    if ":" not in folded_title or not user:
        return None
    namespace, page_name = folded_title.split(":", 1)
    if namespace not in {"usuario", "usuaria", "usuario(a)"}:
        return None
    owner = page_name.split("/", 1)[0].strip().casefold()
    normalized_user = unicodedata.normalize("NFKD", user).encode("ascii", "ignore").decode().casefold()
    if owner != normalized_user:
        return None
    added = str(diff.get("added") or "")
    removed = str(diff.get("removed") or "")
    if not added or len(added) > 1800:
        return None
    if count_external_links(added + removed):
        return None
    if max(profanity_score(added), repetition_score(added), nonsense_score(added)) >= 0.75:
        return None
    if re.search(r"(?:compre|contrate|patrocinad[oa]|whatsapp|instagram|telegram\.me|javascript:|<script)", added, re.I):
        return None
    intent = re.search(r"\b(?:planeja|pretende|espera|quer|deseja)\s+(?:ajudar|contribuir|colaborar)\b", added, re.I)
    wiki_work = re.search(r"\b(?:wikipedia|wiki|vandalismo|manuten[cç][aã]o de artigos|artigos)\b", added, re.I)
    if intent and wiki_work:
        return {"factor": 0.30, "reason": "autodescrição benigna na própria página de usuário; intenção de colaborar"}
    return None


def contextual_priority_calibration(change, diff, strong_signals):
    """Conservative contextual discount; never stacks with other discounts."""
    if change.get("type") == "new" or strong_signals:
        return None
    title = str(change.get("title") or "").replace("_", " ").strip()
    folded = unicodedata.normalize("NFKD", title).encode("ascii", "ignore").decode().casefold()
    added = str(diff.get("added") or "")
    removed = str(diff.get("removed") or "")
    own_page_intent = own_user_page_help_intent_adjustment(change, diff)
    if own_page_intent:
        return own_page_intent
    # User pages: only literal punctuation/accent edits, no new links or promotion.
    if folded.startswith(("usuario:", "usuaria:", "usuario(a):")) and not folded.startswith(("usuario discussao:", "usuaria discussao:")):
        adjustment = orthographic_priority_adjustment(diff)
        if (adjustment and not count_external_links(added + removed)
                and not re.search(r"(?:www\.|@|\b(?:instagram|whatsapp|telegram|compre|contrate|patrocinad[oa]|empresa|servicos?)\b)", added + removed, re.I)
                and not re.search(r"\[\[|\{\{|<[^>]+>", added + removed)):
            return {"factor": 0.70, "reason": "correção trivial em página de usuário; conferir contexto"}
    return None


def benign_technical_change(diff):
    """
    Reconhece alterações técnicas mínimas e de baixo risco.

    Nesta primeira versão o redutor é deliberadamente conservador:
    - poucas linhas alteradas;
    - pouca diferença textual;
    - nenhuma heurística forte de vandalismo;
    - mudança isolada de dimensão em px ou pequena alteração numérica
      dentro de um parâmetro de predefinição/infobox.

    O objetivo é reduzir falsos positivos como 250px -> 270px sem
    transformar qualquer mudança numérica em edição automaticamente segura.
    """
    added = normalized_diff_lines(diff.get("added", ""))
    removed = normalized_diff_lines(diff.get("removed", ""))

    if not added or not removed:
        return None

    if len(added) > 3 or len(removed) > 3:
        return None

    added_text = "\n".join(added)
    removed_text = "\n".join(removed)

    if len(added_text) > 500 or len(removed_text) > 500:
        return None

    # Não aplica redutor quando o próprio conteúdo já contém sinal forte.
    signals = [
        profanity_score(added_text),
        repetition_score(added_text),
        destructive_score(added_text, removed_text),
        nonsense_score(added_text),
    ]
    if max(signals) >= 0.75:
        return None

    def skeleton(value):
        # Mantém a estrutura e substitui números por marcador.
        value = value.casefold()
        value = re.sub(r"(?<![\w])\d+(?:[.,]\d+)?(?=\s*px\b)", "<num>", value)
        value = re.sub(r"(?<![\w])\d+(?:[.,]\d+)?(?![\w])", "<num>", value)
        return re.sub(r"\s+", " ", value).strip()

    # Caso mais seguro: uma única linha em que apenas o número mudou.
    if len(added) == 1 and len(removed) == 1:
        old = removed[0]
        new = added[0]

        px_old = re.search(r"(?<!\w)(\d{1,4})\s*px\b", old, flags=re.I)
        px_new = re.search(r"(?<!\w)(\d{1,4})\s*px\b", new, flags=re.I)

        if px_old and px_new and skeleton(old) == skeleton(new):
            old_px = int(px_old.group(1))
            new_px = int(px_new.group(1))

            # Dimensões absurdas não recebem o benefício.
            if 20 <= old_px <= 2000 and 20 <= new_px <= 2000:
                ratio = max(old_px, new_px) / max(1, min(old_px, new_px))
                if ratio <= 2.0:
                    return {
                        "factor": 0.55,
                        "reason": "alteração técnica mínima de dimensão de imagem",
                    }

        # Pequena troca numérica isolada em parâmetro de predefinição.
        # Exige '=' para não reduzir datas/quantidades alteradas em prosa.
        if "=" in old and "=" in new and skeleton(old) == skeleton(new):
            nums_old = re.findall(r"(?<!\w)\d+(?:[.,]\d+)?(?!\w)", old)
            nums_new = re.findall(r"(?<!\w)\d+(?:[.,]\d+)?(?!\w)", new)

            if len(nums_old) == 1 and len(nums_new) == 1:
                try:
                    a = float(nums_old[0].replace(",", "."))
                    b = float(nums_new[0].replace(",", "."))
                    magnitude = max(abs(a), abs(b), 1.0)
                    relative_change = abs(a - b) / magnitude
                except Exception:
                    relative_change = 1.0

                if relative_change <= 0.25:
                    return {
                        "factor": 0.70,
                        "reason": "pequena alteração numérica em parâmetro técnico",
                    }

    return None


def is_discussion_namespace(change):
    """Reconhece espaços de conversa, inclusive páginas de ajuda comunitária.

    Não trata todo o namespace Ajuda como discussão: apenas páginas
    reconhecidas como locais de perguntas e respostas recebem o redutor.
    """
    title = str(change.get("title") or "").replace("_", " ").strip()
    normalized = unicodedata.normalize("NFKD", title).encode("ascii", "ignore").decode().casefold()
    discussion_help = (
        "ajuda:tire suas duvidas",
        "ajuda:informe um erro",
        "ajuda:contato/fale com a wikipedia",
    )
    if any(normalized == prefix or normalized.startswith(prefix + "/") for prefix in discussion_help):
        return True
    # Páginas comunitárias de conversa explicitamente identificadas.
    if normalized.startswith(("wikipedia:esplanada/", "wikipedia:pedidos/", "wikipedia:cafe dos novatos")):
        return True
    try:
        namespace = int(change.get("namespace"))
        if namespace > 0 and namespace % 2 == 1:
            return True
    except (TypeError, ValueError):
        pass
    if ":" not in title:
        return False
    prefix = title.split(":", 1)[0].casefold()
    return "discussão" in prefix or "discussao" in prefix or prefix.endswith(" talk")


def looks_like_signed_discussion_comment(added_text):
    """
    Detecta uma assinatura típica já expandida pelo MediaWiki:
    usuário/contribuições + horário/data + UTC.
    """
    value = str(added_text or "")

    timestamp = bool(
        re.search(
            r"\b\d{1,2}h\d{2}min\s+de\s+\d{1,2}\s+de\s+"
            r"[A-Za-zÀ-ÿ]+\s+de\s+\d{4}\s*\(UTC\)",
            value,
            flags=re.I,
        )
        or
        re.search(
            r"\b\d{1,2}:\d{2},\s*\d{1,2}\s+[A-Za-zÀ-ÿ]+\s+\d{4}\s*\(UTC\)",
            value,
            flags=re.I,
        )
    )

    identity_marker = bool(
        re.search(
            r"(Especial:Contribui|Usu[aá]ri[oa](?:\(a\))?:|discuss[aã]o)",
            value,
            flags=re.I,
        )
    )

    raw_signature = "~~~~" in value

    return raw_signature or (timestamp and identity_marker)


def count_external_links(value):
    return len(
        re.findall(
            r"https?://[^\s\]\[<>\"']+",
            str(value or ""),
            flags=re.I,
        )
    )


def discussion_comment_body(added):
    """Extrai a mensagem sem o cabeçalho de orientação e a assinatura final."""
    value = re.sub(
        r"^\s*==\s*Pergunta de\s+\[\[(?:User|Usu[aá]rio(?:\(a\))?):[^\]\n]+\]\]"
        r"\s*\([^\n()]+\)\s*==\s*\n", "", str(added or ""), flags=re.I,
    )
    # Assinatura expandida termina em data UTC. Preserva a prosa anterior.
    timestamp = re.search(
        r"\b\d{1,2}h\d{2}min\s+de\s+\d{1,2}\s+de\s+"
        r"[A-Za-zÀ-ÿ]+\s+de\s+\d{4}\s*\(UTC\)\s*$",
        value, re.I,
    )
    if timestamp:
        prefix = value[:timestamp.start()]
        # Identidade deve aparecer perto do horário; não apaga links arbitrários.
        signature = re.search(
            r"[-–—]*\s*\[\[(?:User|Usu[aá]rio(?:\(a\))?|Especial:Contribui[^:\n]*):"
            r"[^\]\n]{1,200}\]\](?:\s*\(\[\[(?:User talk|Usu[aá]rio(?:\(a\))?"
            r"\s+Discuss[aã]o):[^\]\n]{1,200}\]\]\))?\s*$",
            prefix, re.I,
        )
        if signature:
            return prefix[:signature.start()].strip()
    return re.sub(r"(?<!~)~~~~\s*$", "", value).strip()


def contextual_discussion_adjustment(change, diff, strong_signals):
    """Reduz a prioridade de mensagens rotineiras em páginas de discussão."""
    added = str(diff.get("added", "") or "")
    removed = str(diff.get("removed", "") or "")
    signed = looks_like_signed_discussion_comment(added)
    talk = is_discussion_namespace(change)
    if talk:
        body = discussion_comment_body(added)
        # Apenas acréscimos. Não encobre remoção, insultos, spam ou repetição.
        # URLs da assinatura não contam como spam; URLs da mensagem contam.
        links = count_external_links(body)
        body_signals = max(profanity_score(body), repetition_score(body), nonsense_score(body))
        if (not removed.strip() and strong_signals == 0 and body_signals < 0.75
                and (signed or re.search(r"[^\W\d_]{2,}", body))
                and links <= (1 if signed else 0) and len(body) >= 4
                and (signed or (len(body) <= 1800 and not re.search(r"\{\{|<[^>]+>", body)))
                and not re.search(r"(?:compre|contrate|patrocinad[oa]|whatsapp|telegram\.me)", body, re.I)):
            return {
                "multiplier": 0.15,
                "additive": 0.0,
                "reason": "mensagem acrescentada em discussão sem sinais suspeitos",
                "kind": "talk_append",
            }
        # Não aplica redutor genérico a edições com remoções ou links externos.
        return None
    if not talk and signed:
        return {
            "multiplier": 1.0,
            "additive": 0.10 + min(0.10, 0.05 * count_external_links(added)),
            "reason": "formato de mensagem de discussão inserido fora de página de discussão",
            "kind": "signed_outside_talk",
        }
    return None




def new_page_legitimacy_signals(change, diff):
    """
    Sinais positivos avaliados imediatamente na primeira revisão.
    Eles reduzem risco contextual, mas não neutralizam sinais locais fortes.
    """
    added = str(diff.get("added", "") or "")
    lowered = added.casefold()

    # Referências: conta <ref> e templates de citação; limita o redutor.
    ref_count = len(re.findall(r"<ref\b", lowered))
    cite_count = len(re.findall(r"\{\{\s*(?:citar|cite)\b", lowered))
    source_count = max(ref_count, cite_count)

    if source_count >= 4:
        reference_reduction = 0.20
    elif source_count >= 2:
        reference_reduction = 0.15
    elif source_count >= 1:
        reference_reduction = 0.07
    else:
        reference_reduction = 0.0

    # Imagem é um sinal leve, pois é fácil de reproduzir artificialmente.
    has_image = bool(re.search(
        r"\[\[\s*(?:ficheiro|arquivo|file|imagem)\s*:",
        lowered,
        flags=re.I
    ))
    image_reduction = 0.05 if has_image else 0.0

    # Interwikis via Wikidata: forte redutor. Consulta imediatamente na criação.
    interwiki_count = 0
    wikidata_item = None
    try:
        _, page_data = wikimedia_api_get(
            {
                "action": "query",
                "format": "json",
                "formatversion": 2,
                "prop": "pageprops",
                "ppprop": "wikibase_item",
                "titles": change.get("title", ""),
            },
            timeout=12,
        )
        pages = page_data.get("query", {}).get("pages", [])
        if pages:
            wikidata_item = (pages[0].get("pageprops") or {}).get("wikibase_item")

        if wikidata_item:
            response = requests.get(
                "https://www.wikidata.org/w/api.php",
                params={
                    "action": "wbgetentities",
                    "format": "json",
                    "ids": wikidata_item,
                    "props": "sitelinks",
                },
                headers=HEADERS,
                timeout=12,
            )
            response.raise_for_status()
            entity = response.json().get("entities", {}).get(wikidata_item, {})
            sitelinks = entity.get("sitelinks", {}) or {}
            interwiki_count = sum(
                1 for site in sitelinks
                if site.endswith("wiki") and site != "ptwiki"
            )
    except Exception as exc:
        safe_log(
            f"Falha ao consultar interwikis da página nova "
            f"{change.get('title', '')}: {exc}"
        )

    if interwiki_count >= 10:
        interwiki_reduction = 0.35
    elif interwiki_count >= 3:
        interwiki_reduction = 0.30
    elif interwiki_count >= 1:
        interwiki_reduction = 0.22
    else:
        interwiki_reduction = 0.0

    reasons = []
    if interwiki_count:
        reasons.append(
            f"artigo em {interwiki_count} outra"
            f"{'s' if interwiki_count != 1 else ''} Wikipédia"
            f"{'s' if interwiki_count != 1 else ''}"
        )
    if source_count:
        reasons.append(
            f"{source_count} referência"
            f"{'s' if source_count != 1 else ''}"
        )
    if has_image:
        reasons.append("imagem")

    return {
        "total_reduction": min(
            0.55,
            interwiki_reduction + reference_reduction + image_reduction
        ),
        "interwiki_count": interwiki_count,
        "interwiki_reduction": interwiki_reduction,
        "reference_count": source_count,
        "reference_reduction": reference_reduction,
        "has_image": has_image,
        "image_reduction": image_reduction,
        "wikidata_item": wikidata_item,
        "signals": reasons,
    }

def analyze_new_page(change, diff):
    """
    Avalia imediatamente a primeira revisão de uma página sem Revert Risk.
    Sinais positivos de estrutura enciclopédica reduzem risco contextual,
    preservando um piso quando há sinais locais fortes de vandalismo.
    """
    added = str(diff.get("added", "") or "")
    signal_text = (
        discussion_comment_body(added)
        if is_discussion_namespace(change)
        and looks_like_signed_discussion_comment(added)
        else added
    )

    link_disambiguation = (wikilink_disambiguation_priority_adjustment(diff)
                           if change.get("type") != "new" else None)
    profanity = profanity_score(signal_text)
    # Termos já existentes no rótulo de um link apenas desambiguado não são
    # tratados como linguagem nova introduzida pelo editor.
    if link_disambiguation:
        profanity = min(profanity, 0.20)
    repetition = repetition_score(signal_text)
    nonsense = nonsense_score(signal_text)
    local_signals = [profanity, repetition, nonsense]

    raw_score = max(local_signals) if local_signals else 0.0
    strong_signals = sum(1 for signal in local_signals if signal >= 0.75)
    if strong_signals >= 2:
        raw_score = min(1.0, raw_score + 0.10)

    promotional = new_page_promotional_signals(change, diff)
    promo_signals = promotional.get("signals", [])
    promo_bonus = float(promotional.get("bonus") or 0.0)
    if len(promo_signals) >= 2:
        raw_score = max(raw_score, min(1.0, 0.35 + promo_bonus))

    legitimacy = new_page_legitimacy_signals(change, diff)
    reduction = float(legitimacy.get("total_reduction") or 0.0)

    # Evidências positivas reduzem o risco desde a primeira revisão.
    # Se houver sinal local forte, não permitimos que estrutura "bonita"
    # (refs/imagem/interwiki) o esconda completamente.
    score = max(0.0, raw_score - reduction)
    if max(local_signals or [0.0]) >= 0.85:
        score = max(score, 0.50)

    reasons = []
    if profanity >= 0.75:
        reasons.append("linguagem ofensiva")
    if repetition >= 0.75:
        reasons.append("repetição anormal")
    if nonsense >= 0.75:
        reasons.append("texto possivelmente sem sentido")
    reasons.extend(promo_signals)

    if not reasons:
        reasons.append("página nova sem sinais locais fortes")

    return {
        "score": min(max(score, 0.0), 1.0),
        "raw_score": min(max(raw_score, 0.0), 1.0),
        "revert_risk": None,
        "reason": ", ".join(reasons),
        "new_page_legitimacy": legitimacy,
        "benign_reduction": None,
        "cosmetic_adjustment": None,
        "minimal_adjustment": None,
        "context_adjustment": None,
        "promotional_adjustment": promotional,
        "reference_removal_adjustment": None,
    }


def analyze_vandalism(change, diff, revert_risk):
    added = diff.get("added", "")
    removed = diff.get("removed", "")
    # Na discussão, avalia a prosa sem os números/links da assinatura final.
    talk = is_discussion_namespace(change)
    signal_text = discussion_comment_body(added) if talk else added

    profanity = profanity_score(signal_text)
    repetition = repetition_score(signal_text)
    if talk and re.search(r"\b(\w{2,})(?:\s+\1){7,}\b", signal_text, re.I):
        repetition = 0.95
    destructive = destructive_score(
        added,
        removed
    )
    nonsense = nonsense_score(signal_text)

    signals = [
        profanity,
        repetition,
        destructive,
        nonsense,
    ]

    score = revert_risk

    if max(signals) >= 0.75:
        score += 0.10

    strong_signals = sum(
        1
        for signal in signals
        if signal >= 0.75
    )

    if strong_signals >= 2:
        score += 0.05

    # Regras novas não são cumulativas com redutores já existentes.
    link_disambiguation = (wikilink_disambiguation_priority_adjustment(diff)
                           if change.get("type") != "new" else None)
    # Termos já existentes no rótulo de link desambiguado não são tratados como
    # nova linguagem introduzida pelo editor.
    if link_disambiguation:
        profanity = min(profanity, 0.20)
        signals[0] = profanity
        strong_signals = sum(1 for signal in signals if signal >= 0.75)
    cosmetic_adjustment = None
    if change.get("type") != "new" and max(signals) < 0.75:
        cosmetic_adjustment = (date_placeholder_priority_adjustment(diff)
                               or link_disambiguation
                               or wikilink_removal_priority_adjustment(diff)
                               or reference_template_completion_priority_adjustment(diff)
                               or reference_addition_priority_adjustment(diff)
                               or routine_media_priority_adjustment(diff)
                               or infobox_media_priority_adjustment(diff)
                               or template_reformat_priority_adjustment(diff)
                               or template_parameter_priority_adjustment(diff)
                               or template_single_value_priority_adjustment(change, diff)
                               or numeric_small_change_priority_adjustment(diff)
                               or whitespace_only_priority_adjustment(diff)
                               or reference_date_priority_adjustment(diff)
                               or isolated_wikilink_priority_adjustment(diff))
    prose_rewording = None
    if not talk and change.get("type") != "new" and max(signals) < 0.75:
        prose_rewording = short_prose_rewording_adjustment(diff)
        if prose_rewording:
            cosmetic_adjustment = prose_rewording
    children_adjustment = children_count_priority_adjustment(change, diff)
    if children_adjustment and children_adjustment.get("factor") and not cosmetic_adjustment and max(signals) < 0.75:
        cosmetic_adjustment = children_adjustment
    if not cosmetic_adjustment and max(signals) < 0.75:
        cosmetic_adjustment = (large_constructive_addition_priority_adjustment(change, diff)
                               or contextual_prose_addition_adjustment(change, diff))
    benign = None if cosmetic_adjustment or children_adjustment else benign_technical_change(diff)

    # O redutor técnico atua apenas em mudanças mínimas reconhecidas.
    if benign:
        score *= float(benign.get("factor", 1.0))
    if cosmetic_adjustment:
        score *= float(cosmetic_adjustment["factor"])

    minimal_adjustment = None
    contextual_calibration = contextual_priority_calibration(change, diff, strong_signals)
    if not benign and not cosmetic_adjustment and not change.get("type") == "new" and max(signals) < 0.75:
        minimal_adjustment = (equivalent_wikimarkup_priority_adjustment(diff)
                              or orthographic_priority_adjustment(diff)
                              or minimal_text_priority_adjustment(diff)
                              or name_substitution_priority_adjustment(diff))
        if contextual_calibration and (not minimal_adjustment or contextual_calibration["factor"] < minimal_adjustment["factor"]):
            minimal_adjustment = contextual_calibration
        if minimal_adjustment:
            score *= float(minimal_adjustment["factor"])

    context_adjustment = contextual_discussion_adjustment(
        change,
        diff,
        strong_signals,
    )

    if cosmetic_adjustment:
        context_adjustment = None  # Não acumular descontos para a mesma edição.
    if context_adjustment:
        score *= float(context_adjustment.get("multiplier", 1.0))
        score += float(context_adjustment.get("additive", 0.0))

    promotional_adjustment = new_page_promotional_signals(change, diff)
    if promotional_adjustment["bonus"] > 0:
        score += promotional_adjustment["bonus"]

    reference_removal = reference_removal_priority_adjustment(change, diff)
    if reference_removal:
        score += reference_removal["bonus"]
    if children_adjustment and children_adjustment.get("bonus"):
        score += children_adjustment["bonus"]

    # Aplicar uma única vez após os redutores existentes; Revert Risk original intacto.
    score = min(max(score * GENERAL_PRIORITY_FACTOR, 0.0), 1.0)

    reasons = []

    if revert_risk >= 0.85:
        reasons.append(
            "risco de reversão muito alto"
        )
    elif revert_risk >= 0.70:
        reasons.append(
            "alto risco de reversão"
        )
    elif revert_risk >= 0.45:
        reasons.append(
            "risco de reversão elevado"
        )

    if profanity >= 0.75:
        reasons.append("linguagem ofensiva")

    if repetition >= 0.75:
        reasons.append("repetição anormal")

    if destructive >= 0.75:
        reasons.append(
            "remoção potencialmente destrutiva"
        )

    if nonsense >= 0.75:
        reasons.append(
            "texto possivelmente sem sentido"
        )

    if benign:
        reasons.append(
            str(benign.get("reason") or "alteração técnica mínima")
        )
    if cosmetic_adjustment:
        reasons.append(cosmetic_adjustment["reason"])

    if minimal_adjustment:
        reasons.append(minimal_adjustment["reason"])

    if context_adjustment:
        reasons.append(
            str(
                context_adjustment.get("reason")
                or "ajuste contextual por namespace"
            )
        )

    if reference_removal:
        reasons.append(reference_removal["reason"])
    if children_adjustment and children_adjustment.get("bonus"):
        reasons.append(children_adjustment["reason"])

    reasons.extend(promotional_adjustment.get("signals", []))

    if not reasons:
        reasons.append("edição suspeita")

    return {
        "score": score,
        "revert_risk": revert_risk,
        "reason": ", ".join(reasons),
        "benign_reduction": benign,
        "cosmetic_adjustment": cosmetic_adjustment,
        "minimal_adjustment": minimal_adjustment,
        "context_adjustment": context_adjustment,
        "promotional_adjustment": promotional_adjustment,
        "reference_removal_adjustment": reference_removal,
        "routine_text_adjustment": bool(
            prose_rewording or (context_adjustment and context_adjustment["kind"] == "talk_append")
        ),
    }


# =========================================================
# MENSAGENS DE EDIÇÃO
# =========================================================

def build_diff_url(change):
    revision = change.get("revision", {})
    old_revision = revision.get("old")
    new_revision = revision.get("new")

    if change.get("type") == "new" or not old_revision:
        return (
            "https://pt.wikipedia.org/w/index.php"
            f"?diff={new_revision}"
        )

    return (
        "https://pt.wikipedia.org/w/index.php"
        f"?diff={new_revision}"
        f"&oldid={old_revision}"
    )


def article_link_html(title):
    """Article title linked to the current page; diff remains a separate raw URL."""
    display = str(title or "Sem título")
    url = "https://pt.wikipedia.org/wiki/" + quote(display.replace(" ", "_"), safe="/:()")
    return f'<a href="{html.escape(url, quote=True)}">{html.escape(display)}</a>'


def user_contributions_url(username):
    encoded_username = quote(
        str(username or "").replace("_", " ").strip(),
        safe=""
    )
    return (
        "https://pt.wikipedia.org/w/index.php"
        "?title=Especial%3AContribui%C3%A7%C3%B5es"
        f"&target={encoded_username}"
    )


def user_contributions_link_html(username):
    display_name = str(username or "Desconhecido")
    safe_name = html.escape(display_name)
    safe_url = html.escape(
        user_contributions_url(display_name),
        quote=True
    )
    return f'<a href="{safe_url}">{safe_name}</a>'


def edit_link_html(url):
    safe_url = html.escape(str(url or ""), quote=True)
    return f"🔗 Ver edição — {safe_url}"


def tracked_edit_reply_markup(
    revision_id,
    alert_kind="normal",
    include_resolution_buttons=True
):
    resolution_row = []
    if include_resolution_buttons:
        resolution_row = [
            {
                "text": "✅ Resolver",
                "callback_data": f"resolve:{revision_id}",
            },
        ]

        # "Falso +" só se aplica aos alertas produzidos pelo detector normal.
        # Edições publicadas apenas por observação de conta ou vigilância de
        # página não são classificações positivas do detector.
        if alert_kind == "normal":
            resolution_row.append({
                "text": "⚠️ Falso +",
                "callback_data": f"falsepos:{revision_id}",
            })

    if alert_kind == "observed":
        rows = [
            [{
                "text": "⛔ Desobservar",
                "callback_data": f"unobserve:{revision_id}",
            }],
            [{
                "text": "👁 Vigiar página (6h)",
                "callback_data": f"watch:{revision_id}",
            }],
        ]
    elif alert_kind == "abuse_filter_test_observed":
        rows = [
            [{
                "text": "⛔ Desobservar",
                "callback_data": f"unobserve:{revision_id}",
            }],
            [{
                "text": "🛑 Parar observação teste",
                "callback_data": f"stoptest:{revision_id}",
            }],
        ]
    elif alert_kind == "abuse_filter_test":
        rows = [
            [{
                "text": "🔎 Observar conta (6h)",
                "callback_data": f"observe:{revision_id}",
            }],
            [{
                "text": "🛑 Parar observação teste",
                "callback_data": f"stoptest:{revision_id}",
            }],
        ]
    elif alert_kind == "watched":
        rows = [
            [{
                "text": "🔎 Observar conta (6h)",
                "callback_data": f"observe:{revision_id}",
            }],
            [{
                "text": "🙈 Desvigiar",
                "callback_data": f"unwatch:{revision_id}",
            }],
        ]
    else:
        rows = [
            [{
                "text": "🔎 Observar conta (6h)",
                "callback_data": f"observe:{revision_id}",
            }],
            [{
                "text": "👁 Vigiar página (6h)",
                "callback_data": f"watch:{revision_id}",
            }],
        ]

    if resolution_row:
        rows.append(resolution_row)

    return {"inline_keyboard": rows}


def reply_markup_without_resolution_buttons(reply_markup, revision_id):
    """Remove Resolver e Falso +, preservando os dois botões superiores."""
    if not isinstance(reply_markup, dict):
        return tracked_edit_reply_markup(
            revision_id,
            include_resolution_buttons=False
        )

    blocked = {
        f"resolve:{revision_id}",
        f"falsepos:{revision_id}",
    }
    rows = []

    for row in reply_markup.get("inline_keyboard", []):
        if not isinstance(row, list):
            continue

        cleaned = [
            button
            for button in row
            if not (
                isinstance(button, dict)
                and button.get("callback_data") in blocked
            )
        ]
        if cleaned:
            rows.append(cleaned)

    return {"inline_keyboard": rows} if rows else None



def tracked_queue_item(
    change,
    message,
    title,
    stats_payload=None,
    alert_kind="normal"
):
    revision = change.get("revision", {})
    test_case_id = change.get("_abuse_filter_test_case_id")
    reply_markup = tracked_edit_reply_markup(
        revision.get("new"),
        alert_kind=alert_kind,
    )
    if test_case_id and alert_kind not in (
        "abuse_filter_test",
        "abuse_filter_test_observed",
    ):
        rows = reply_markup.setdefault("inline_keyboard", [])
        rows.insert(1, [{
            "text": "🛑 Parar observação teste",
            "callback_data": f"stoptest:{revision.get('new')}",
        }])

    return {
        "message": message,
        "title": title,
        "track_revision": True,
        "revision_id": revision.get("new"),
        "rcid": change.get("id"),
        "page_title": change.get("title"),
        "username": change.get("user"),
        "edit_comment": change.get("comment") or "Sem resumo",
        "revision_timestamp": _event_revision_timestamp(change),
        "diff_url": build_diff_url(change),
        "stats_payload": stats_payload,
        "alert_kind": alert_kind,
        "abuse_filter_test_case_id": test_case_id,
        "abuse_filter_test_trigger": bool(change.get("_abuse_filter_test_trigger")),
        "parse_mode": "HTML",
        "reply_markup": reply_markup,
    }


def telegram_byte_delta_line(change):
    lengths = change.get("length")
    if not isinstance(lengths, dict):
        return ""

    old_length = lengths.get("old")
    new_length = lengths.get("new")
    if not isinstance(old_length, int) or isinstance(old_length, bool) or not isinstance(new_length, int) or isinstance(new_length, bool):
        return ""

    delta = new_length - old_length
    if delta > 0:
        return f"🟢 +{delta} bytes"
    if delta < 0:
        return f"🔴 {delta} bytes"
    return "⚪ 0 bytes"


def format_observed_message(change, observation):
    reason = (observation.get("reason") or "").strip()
    reason_line = f"\n📌 Motivo: {html.escape(reason)}\n" if reason else ""
    mention = observation.get("observer_mention")
    observer_line = f"\n🔔 Observação solicitada por: {html.escape(mention)}" if mention else ""
    return (
        "👁 Edição de conta observada\n\n"
        f"👤 {user_contributions_link_html(change.get('user', 'Desconhecido'))}\n"
        f"📝 {article_link_html(change.get('title', 'Sem título'))}\n"
        f"💬 {html.escape(str(change.get('comment') or 'Sem resumo'))}\n"
        f"{telegram_byte_delta_line(change)}\n"
        f"{reason_line}\n"
        f"{edit_link_html(build_diff_url(change))}"
        f"{observer_line}"
    )


def format_watched_message(change):
    return (
        "👁 Edição em página vigiada\n\n"
        f"📝 {article_link_html(change.get('title', 'Sem título'))}\n"
        f"👤 {user_contributions_link_html(change.get('user', 'Desconhecido'))}\n"
        f"💬 {html.escape(str(change.get('comment') or 'Sem resumo'))}\n"
        f"{telegram_byte_delta_line(change)}\n\n"
        f"{edit_link_html(build_diff_url(change))}"
    )


# Avisos substituídos da ptwiki e do Huggle deixam identificadores no wikitexto.
_WARNING_TEMPLATE = (
    r"(?:aviso[- _]vandalismo[123]?|vandalismo|huggle/warn-[1234](?:im)?"
    r"|aviso[- _]cite[ _]+fonte[123]?)"
)
_WARNING_MARKER = re.compile(
    r"<!--\s*(?:Substitu[ií]d[oa]\s+d[ae]\s+)?(?:Predefinição|Template)\s*:\s*"
    + _WARNING_TEMPLATE + r"\s*(?:\|\s*[123]\s*)?-->",
    re.IGNORECASE,
)
_WARNING_TRANSCLUSION = re.compile(
    r"\{\{\s*(?:(?:safesubst|subst)\s*:\s*)?(?:(?:Predefinição|Template)\s*:\s*)?"
    + _WARNING_TEMPLATE + r"\s*(?=\||\}\})",
    re.IGNORECASE,
)
_WARNING_PHRASES = (
    "não parece ser construtiva (com algumas características de vandalismo) e teve de ser revertida",
    "as suas edições parecem ter constituído vandalismo e foram revertidas",
    "último aviso. se voltar a vandalizar a wikipédia",
    "por favor, pare de vandalizar páginas da wikipédia",
    "vandalizar qualquer página da wikipédia prejudica o trabalho de outros usuários",
    "insistir nisso poderá ser considerado vandalismo e levar a um bloqueio",
)
_WARNING_SUMMARY = re.compile(
    r"^(?:(?:primeir[oa]|segund[oa]|terceir[oa]|[uú]ltimo|\d+[º°o]?)\s+)?"
    r"aviso\s+(?:sobre\s+|de\s+|por\s+)(?:vandalismo|falta de fontes?)\b",
    re.IGNORECASE,
)


def contains_previous_warning(wikitext):
    wikitext = re.sub(r"<nowiki\b[^>]*>.*?</nowiki\s*>", "", wikitext, flags=re.I | re.S)
    if _WARNING_MARKER.search(wikitext):
        return True
    wikitext = re.sub(r"<!--.*?-->", "", wikitext, flags=re.S)
    if _WARNING_TRANSCLUSION.search(wikitext):
        return True
    plain = re.sub(r"\[\[[^\[\]|]+\|([^\[\]]+)\]\]", r"\1", wikitext)
    plain = " ".join(html.unescape(plain).replace("'''", "").casefold().split())
    return any(phrase in plain for phrase in _WARNING_PHRASES)


def public_alert_history_query(params):
    try:
        _, data = wikimedia_api_get(
            {"action": "query", "format": "json", "formatversion": 2, **params},
            timeout=5,
            require_auth_when_available=False,
        )
    except (requests.exceptions.RequestException, ValueError) as exc:
        print("⚠️ Consulta ao histórico do alerta indisponível:", safe_exception(exc))
        return {}
    if not isinstance(data, dict) or "error" in data or not isinstance(data.get("query"), dict):
        return {}
    return data


def previous_warning(username, cutoff):
    data = public_alert_history_query({
        "titles": f"User talk:{username}",
        "prop": "revisions",
        "rvprop": "content|comment|tags",
        "rvslots": "main",
        "rvstart": cutoff,
        "rvdir": "older",
        "rvlimit": 1,
    })
    pages = data.get("query", {}).get("pages") or []
    if len(pages) != 1 or pages[0].get("invalid"):
        return None
    revisions = pages[0].get("revisions", [])
    if not revisions:
        return False
    revision = revisions[0]
    content = revision.get("slots", {}).get("main", {}).get("content")
    if not isinstance(content, str):
        return None
    if re.match(r"\s*#\s*(?:redirect|redirecionamento)\b", content, re.I):
        return None
    if contains_previous_warning(content):
        return True
    # Ronda e Reversão e Avisos também são usados em ações sem aviso.
    tags = revision.get("tags") or []
    summary = (revision.get("comment") or "").strip()
    return bool({"Ronda", "diff-tools"}.intersection(tags) and _WARNING_SUMMARY.match(summary))


def previous_alert_history(username, revision_timestamp):
    if not username or not revision_timestamp:
        return "Indisponível"
    # A API tem precisão de segundos e inclui o instante de corte.
    try:
        cutoff = datetime.fromtimestamp(
            math.ceil(revision_timestamp) - 1, timezone.utc
        ).strftime("%Y-%m-%dT%H:%M:%SZ")
    except (ValueError, OverflowError, OSError):
        return "Indisponível"
    block_result = public_alert_history_query({
        "list": "logevents",
        "leaction": "block/block",
        "letitle": f"User:{username}",
        "lestart": cutoff,
        "ledir": "older",
        "leprop": "type",
        "lelimit": 1,
    })
    events = block_result.get("query", {}).get("logevents")
    if isinstance(events, list) and any(event.get("action") == "block" for event in events):
        return "Sim"

    warning = previous_warning(username, cutoff)
    if warning is True:
        return "Sim"
    if warning is False and events == [] and "continue" not in block_result:
        return "Não"
    return "Indisponível"


def format_message(change, result, cope_b=None, prior_history=None):
    final_score = round(
        result["score"] * 100
    )

    is_new_page = change.get("type") == "new"

    heading = (
        "🆕 Possível edição incorreta — página criada"
        if is_new_page
        else "🚨 Possível edição incorreta"
    )

    if is_new_page:
        raw_score = round(float(result.get("raw_score", result["score"])) * 100)
        legitimacy = result.get("new_page_legitimacy") or {}
        positive_lines = []

        interwiki_count = int(legitimacy.get("interwiki_count") or 0)
        if interwiki_count:
            positive_lines.append(
                f"🌐 − artigo em {interwiki_count} outra"
                f"{'s' if interwiki_count != 1 else ''} Wikipédia"
                f"{'s' if interwiki_count != 1 else ''}"
            )

        reference_count = int(legitimacy.get("reference_count") or 0)
        if reference_count:
            positive_lines.append(
                f"📚 − {reference_count} referência"
                f"{'s' if reference_count != 1 else ''}"
            )

        if legitimacy.get("has_image"):
            positive_lines.append("🖼 − contém imagem")

        risk_line = (
            f"🧭 Risco heurístico: {final_score}%"
            + (f" (bruto {raw_score}%)" if positive_lines else "")
        )
        if positive_lines:
            risk_line += "\n" + "\n".join(positive_lines)
        risk_line = telegram_assessment_html(
            None, cope_b, risk_text=risk_line, prior_history=prior_history
        )
    else:
        risk_line = telegram_assessment_html(
            result["revert_risk"], cope_b, prior_history=prior_history
        )

    return (
        f"{heading}\n\n"
        f"📝 {article_link_html(change.get('title', 'Sem título'))}\n"
        f"👤 {user_contributions_link_html(change.get('user', 'Desconhecido'))}\n"
        f"💬 {html.escape(str(change.get('comment') or 'Sem resumo'))}\n"
        f"{telegram_byte_delta_line(change)}\n\n"
        f"{risk_line}\n\n"
        f"{edit_link_html(build_diff_url(change))}"
    )


# =========================================================
# WORKER DE ANÁLISE
# =========================================================

# Verificação de possíveis cópias em artigos.
COPYVIO_TITLE = WIKI_ALLOWED_TITLE_PREFIX + "Suspeitas de cópia"
COPYVIO_STATE_FILE = data_path("ptwiki_copyvio.json")
COPYVIO_QUEUE = queue.Queue(maxsize=256)
COPYVIO_BRAVE_KEY = os.environ.get("BRAVE_SEARCH_API_KEY", "").strip()
COPYVIO_MODE = os.environ.get("PTWIKI_COPYVIO_MODE", "publish").strip().lower()
COPYVIO_MARKER = re.compile(r"(?ms)^<!-- copyvio:(\d+) -->\n.*?^<!-- /copyvio:\1 -->$")


def copyvio_tokens(text):
    return re.findall(r"[^\W_]+", unicodedata.normalize("NFC", text).casefold())


def copyvio_prose(text):
    text = re.sub(r"<!--.*?-->|<ref\b[^>]*(?:/>|>.*?</ref\s*>)|<blockquote\b[^>]*>.*?</blockquote\s*>",
                  " ", text, flags=re.I | re.S)
    # Remove nested templates as well as ordinary templates.
    while "{{" in text:
        cleaned = re.sub(r"\{\{[^{}]*\}\}", " ", text)
        if cleaned == text:
            break
        text = cleaned
    text = re.sub(r'“[^”\n]+”|"[^"\n]+"', " ", text)
    text = re.sub(r"\[\[(?:Ficheiro|Arquivo|Imagem|Categoria):[^\]]*\]\]", " ", text, flags=re.I)
    text = re.sub(r"\[\[(?:[^\[\]|]+\|)?([^\[\]|]+)\]\]", r"\1", text)
    text = re.sub(r"\[https?://\S+?\s+([^\]]+)\]", r"\1", text)
    text = re.sub(r'https?://[^\s<>{}\[\]|"\']+', " ", text)
    return re.sub(r"<[^>]*>|'{2,}", " ", html.unescape(text))


def copyvio_additions(before, after):
    old_lines = before.splitlines(keepends=True)
    new_lines = after.splitlines(keepends=True)
    additions = []
    for op, a, b, c, d in difflib.SequenceMatcher(None, old_lines, new_lines).get_opcodes():
        if op == "insert":
            additions.append("".join(new_lines[c:d]))
        elif op == "replace":
            old, new = "".join(old_lines[a:b]), "".join(new_lines[c:d])
            # Compare words and punctuation, retaining original text and spacing.
            old_parts = re.findall(r"\w+|[^\w\s]|\s+", old)
            new_parts = re.findall(r"\w+|[^\w\s]|\s+", new)
            for tag, _, _, start, end in difflib.SequenceMatcher(None, old_parts, new_parts).get_opcodes():
                if tag in {"insert", "replace"}:
                    additions.append("".join(new_parts[start:end]))
    return additions


def copyvio_url(value):
    try:
        url = urlparse(value)
        host = (url.hostname or "").rstrip(".").encode("idna").decode("ascii").lower()
        if (url.scheme not in {"http", "https"} or not host or url.username is not None
                or url.port not in {None, 80 if url.scheme == "http" else 443}
                or re.search(r'[\s<>{}\[\]|"\\]', value)
                or any(host == domain or host.endswith("." + domain)
                       for domain in ("wikipedia.org", "wikimedia.org", "wikiwand.com", "wikipedia-on-ipfs.org"))):
            return None
        return url, host
    except (UnicodeError, ValueError):
        return None


class CopyvioHTML(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts = []
        self.ignored = []

    def handle_starttag(self, tag, attrs):
        if tag in {"head", "script", "style", "nav", "footer", "noscript", "svg"}:
            self.ignored.append(tag)
        elif not self.ignored and tag in {"p", "div", "li", "br", "section", "article", "td"}:
            self.parts.append("\n")

    def handle_endtag(self, tag):
        if self.ignored and self.ignored[-1] == tag:
            self.ignored.pop()

    def handle_data(self, data):
        if not self.ignored:
            self.parts.append(data)


def copyvio_fetch_source(value):
    # Pin each connection to a resolved public address, including after redirects.
    for _ in range(4):
        validated = copyvio_url(value)
        if not validated:
            return ""
        url, host = validated
        port = 443 if url.scheme == "https" else 80
        addresses = {record[4][0] for record in socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)}
        if not addresses or any(not ipaddress.ip_address(address).is_global
                                or ipaddress.ip_address(address).is_multicast for address in addresses):
            return ""
        address = sorted(addresses)[0]
        if port == 443:
            pool = urllib3.HTTPSConnectionPool(address, port, server_hostname=host,
                                               assert_hostname=host, cert_reqs="CERT_REQUIRED")
        else:
            pool = urllib3.HTTPConnectionPool(address, port)
        path = url.path or "/"
        if url.query:
            path += "?" + url.query
        try:
            response = pool.urlopen("GET", path, redirect=False, retries=False, preload_content=False,
                                    timeout=urllib3.Timeout(connect=4, read=5),
                                    headers={"Host": host, "User-Agent": "TelesGramBot/1.0 (pt.wikipedia.org/wiki/User:TelesGramBot)",
                                             "Accept-Encoding": "identity"})
            try:
                if response.status in {301, 302, 303, 307, 308} and response.headers.get("Location"):
                    value = urljoin(value, response.headers["Location"])
                    continue
                content_type = response.headers.get("Content-Type", "")
                if response.status != 200 or not content_type.lower().startswith(("text/html", "text/plain", "application/xhtml+xml")):
                    return ""
                deadline = time.monotonic() + 8
                chunks = []
                for _ in range(32):
                    chunk = response.read(32768, decode_content=False)
                    if not chunk:
                        break
                    chunks.append(chunk)
                    if time.monotonic() > deadline:
                        return ""
                if response.headers.get("Content-Encoding", "identity").lower() != "identity":
                    return ""
                charset = re.search(r"charset=([\w-]+)", content_type, re.I)
                try:
                    body = b"".join(chunks).decode(charset[1] if charset else "utf-8", errors="replace")
                except LookupError:
                    return ""
                if content_type.lower().startswith("text/plain"):
                    return body
                parser = CopyvioHTML()
                parser.feed(body)
                return "".join(parser.parts)
            finally:
                response.close()
        finally:
            pool.close()
    return ""


def copyvio_sentences(text):
    sentences = re.split(r"(?<=[.!?])\s+|\n+", text)
    return sorted((part.strip() for part in sentences if len(set(copyvio_tokens(part))) >= 12),
                  key=lambda part: len(set(copyvio_tokens(part))), reverse=True)


def copyvio_match(prose, source, sentences):
    target = " " + " ".join(copyvio_tokens(source)) + " "
    words = copyvio_tokens(prose)
    # Scan 40-word windows in the added prose; stop on the first confirmed match.
    for index in range(len(words) - 39):
        evidence = words[index:index + 40]
        if " " + " ".join(evidence) + " " in target:
            return [evidence]
    matches = {}
    for sentence in sentences:
        tokens = tuple(copyvio_tokens(sentence))
        if tokens not in matches and " " + " ".join(tokens) + " " in target:
            matches[tokens] = list(tokens)
            if len(matches) == 2:
                return list(matches.values())
    return []


def copyvio_brave_search(sentence, state):
    month = datetime.now(timezone.utc).strftime("%Y-%m")
    budget = state.setdefault("budget", {})
    if budget.get("month") != month:
        budget.update(month=month, used=0, first_success=False)
    if budget["used"] >= 1000:
        return []
    budget["used"] += 1
    atomic_write_json(COPYVIO_STATE_FILE, state)
    response = requests.get("https://api.search.brave.com/res/v1/web/search",
                            headers={"X-Subscription-Token": COPYVIO_BRAVE_KEY},
                            params={"q": '"' + " ".join(copyvio_tokens(sentence)[:18]) + '"',
                                    "search_lang": "pt", "count": 3}, timeout=12)
    if response.status_code != 200:
        print("🔎 Brave Search: HTTP", response.status_code, flush=True)
        return []
    if not budget.get("first_success"):
        print("🔎 Brave Search: primeira consulta bem-sucedida.", flush=True)
        budget["first_success"] = True
    return [item.get("url", "") for item in response.json().get("web", {}).get("results", [])]


def copyvio_candidate(change, state):
    user = change.get("user", "")
    if not user or is_wikipedia_admin(user) or get_ignored_user(user) or not should_evaluate_user(user):
        return None
    rev = change["revision"]
    revision_id = int(rev["new"])
    before = "" if change["type"] == "new" else _revision_content_for_diff(rev["old"])
    after = _revision_content_for_diff(revision_id)
    if not after or (change["type"] != "new" and not before and (change.get("length") or {}).get("old", 0)):
        return None
    additions = copyvio_additions(before, after)
    byte_count = sum(len(part.encode("utf-8")) for part in additions)
    if byte_count <= 3000:
        return None
    prose_parts = [copyvio_prose(part) for part in additions]
    sentences = copyvio_sentences("\n".join(prose_parts))
    if sum(len(copyvio_tokens(part)) for part in prose_parts) < 24:
        return None
    urls = re.compile(r'https?://[^\s<>{}\[\]|"\']+')
    old_urls = set(urls.findall(before))
    seen = set()

    def compare(candidates):
        for url in candidates:
            if url in seen or not copyvio_url(url):
                continue
            seen.add(url)
            try:
                source = copyvio_fetch_source(url)
            except (OSError, urllib3.exceptions.HTTPError, ValueError):
                continue
            if not source:
                continue
            for part in prose_parts:
                evidence = copyvio_match(part, source, [])
                if evidence:
                    return url, evidence
            evidence = copyvio_match("", source, sentences)
            if evidence:
                return url, evidence
        return None

    new_urls = list(dict.fromkeys(url for url in urls.findall(after) if url not in old_urls and copyvio_url(url)))
    match = compare(new_urls[:2])
    for sentence in sentences[:2]:
        if match:
            break
        match = compare(copyvio_brave_search(sentence, state))
    if not match:
        return None
    url, evidence = match
    return {"revision": revision_id, "parent": int(rev.get("old") or 0),
            "page": int(change.get("page_id") or 0), "title": change["title"], "user": user,
            "time": int(change.get("timestamp") or time.time()), "bytes": byte_count,
            "source": url, "evidence": evidence, "status": "Trecho sinalizado presente",
            "status_revision": 0}


def copyvio_update_status(record):
    params = {"action": "query", "format": "json", "formatversion": 2, "prop": "revisions",
              "rvprop": "ids|content|tags", "rvslots": "main", "rvlimit": 1}
    params["pageids" if record["page"] else "titles"] = record["page"] or record["title"]
    _, result = wikimedia_api_get(params)
    if result.get("error"):
        return False
    pages = result.get("query", {}).get("pages", [])
    if not pages:
        return False
    page = pages[0]
    if "missing" in page or "invalid" in page:
        deletion = get_latest_deletion_log(record["title"])
        if not deletion or not deletion.get("timestamp"):
            return False
        if datetime.fromisoformat(deletion["timestamp"].replace("Z", "+00:00")).timestamp() < record["time"]:
            return False
        status, status_revision = "Artigo eliminado", 0
    else:
        revisions = page.get("revisions", [])
        if not revisions:
            return False
        revision = revisions[0]
        content = revision.get("slots", {}).get("main", {}).get("content")
        if content is None:
            return False
        record["title"] = page.get("title") or record["title"]
        target = " " + " ".join(copyvio_tokens(copyvio_prose(content))) + " "
        windows = [words[index:index + 8] for words in record["evidence"]
                   for index in range(len(words) - 7)]
        present = sum(" " + " ".join(window) + " " in target for window in windows)
        if present == len(windows):
            status = ("Trecho reinserido" if record["status"] in
                      {"Trecho removido", "Edição revertida", "Artigo eliminado", "Trecho parcialmente removido"}
                      else record["status"])
        elif present:
            status = "Trecho parcialmente removido"
        else:
            reverted = (record["parent"] and content == _revision_content_for_diff(record["parent"])
                        and revision["revid"] != record["revision"])
            status = "Edição revertida" if reverted or record["status"] == "Edição revertida" else "Trecho removido"
        status_revision = revision["revid"]
    if status == record["status"]:
        return False
    record.update(status=status, status_revision=status_revision)
    return True


def copyvio_card(record):
    revision = record["revision"]
    title = wiki_safe_text(record["title"]).replace("{", "&#123;").replace("}", "&#125;")
    user = wiki_safe_text(record["user"]).replace("{", "&#123;").replace("}", "&#125;")
    source = record["source"].replace("&", "&amp;").replace("'", "&#39;")
    when = datetime.fromtimestamp(record["time"], timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    excerpt = " … ".join(" ".join(words[:12]) for words in record["evidence"])
    status_link = (f" · [[Especial:Diff/{record['status_revision']}|revisão em que a situação foi verificada]]"
                   if record["status_revision"] else "")
    return (
        f"<!-- copyvio:{revision} -->\n"
        '<div class="plainlinks" style="border:1px solid #a2a9b1;border-left:4px solid #ac6600;'
        'padding:0.6em 0.9em;margin:0.4em 0">\n'
        f"'''⚠️ Suspeita de cópia''' · {title} · [[Especial:Diff/{revision}|Ver diff]]\n\n"
        f"{user} · {when} · {record['bytes']} bytes adicionados\n\n"
        f"'''Fonte candidata''' · [{source} Abrir fonte]\n\n"
        f"'''Trecho coincidente''' · «{wiki_safe_text(excerpt)}»\n\n"
        f"'''Situação do texto''' · {record['status']}{status_link}\n"
        f"</div>\n<!-- /copyvio:{revision} -->"
    )


def copyvio_merge_page(current, update):
    if not current.strip():
        current = ("__TOC__\n"
                   "Suspeitas de cópia detectadas em artigos. Confira o diff, a fonte, a atribuição e a licença. "
                   "Para avaliar, edite a seção do cartão e registre o resultado, a justificativa e a assinatura.\n")
    marker = "<!-- copyvio-monitor -->"
    if marker not in current:
        current = (
            marker + "\nEsta página reúne suspeitas de cópia sinalizadas "
            "pelo TelesGramBot para avaliação editorial.\n\n" + current
        )
    incoming = {match[1]: match[0] for match in COPYVIO_MARKER.finditer(update)}
    present = set()

    def replace(match):
        present.add(match[1])
        return incoming.get(match[1], match[0])

    current = COPYVIO_MARKER.sub(replace, current)
    new_cards = []
    for revision, card in reversed(list(incoming.items())):
        if revision in present:
            continue
        new_cards.append(f'== Revisão {revision} ==\n<span id="copia-{revision}"></span>\n{card}\n\n'
                         "'''Avaliação editorial''' · Pendente\n")
    return current.rstrip() + ("\n\n" + "\n".join(new_cards) if new_cards else "") + "\n"


def copyvio_worker():
    if not COPYVIO_BRAVE_KEY or COPYVIO_MODE not in {"shadow", "publish"}:
        reason = "chave Brave ausente no job" if not COPYVIO_BRAVE_KEY else "modo inválido ou desativado"
        print("🔎 Suspeitas de cópia desativadas:", reason, flush=True)
        return
    print("🔎 Monitor de suspeitas de cópia iniciado. Modo:", COPYVIO_MODE, flush=True)
    next_report = time.monotonic() + 900
    state = load_json(COPYVIO_STATE_FILE, {})
    records = state.setdefault("records", {})
    processed = state.setdefault("processed", {})
    last_refresh = 0
    offset = 0
    next_publish = 0
    while True:
        try:
            try:
                change = COPYVIO_QUEUE.get(timeout=3)
            except queue.Empty:
                change = None
            if change is not None:
                revision = str(change["revision"]["new"])
                if revision not in processed and revision not in records:
                    record = copyvio_candidate(change, state)
                    processed[revision] = int(time.time())
                    if record:
                        records[revision] = record
                        print("🔎 Suspeita de cópia:", revision, "|", COPYVIO_MODE)
                    cutoff = time.time() - 7 * 86400
                    state["processed"] = processed = {key: ts for key, ts in processed.items() if ts >= cutoff}
                    atomic_write_json(COPYVIO_STATE_FILE, state)
            if records and time.monotonic() - last_refresh >= 60:
                last_refresh = time.monotonic()
                recent = [record for record in records.values() if time.time() - record["time"] < 30 * 86400]
                if recent:
                    offset %= len(recent)
                    batch = (recent[offset:] + recent[:offset])[:8]
                    offset += len(batch)
                    for record in batch:
                        if copyvio_update_status(record):
                            atomic_write_json(COPYVIO_STATE_FILE, state)
            if time.monotonic() >= next_report:
                next_report = time.monotonic() + 900
                print("🔎 Monitor de suspeitas de cópia:",
                      len(processed), "revisões examinadas na triagem |",
                      state.get("budget", {}).get("used", 0), "consultas no mês UTC |",
                      len(records), "suspeitas registradas", flush=True)
            if COPYVIO_MODE == "publish" and time.monotonic() >= next_publish:
                next_publish = time.monotonic() + 30
                queue_wiki_edit(COPYVIO_TITLE, "\n\n".join(map(copyvio_card, records.values())) or "<!-- copyvio startup -->",
                                "Atualizando cartões de suspeita de cópia")
        except Exception as error:
            # Avoid exposing search phrases, URLs, or credentials in error logs.
            print("⚠️ Verificação de cópia:", type(error).__name__)


def analysis_worker():
    print("✅ Worker de análise iniciado.")

    while True:
        change = analysis_queue.get()

        try:
            revision = change.get("revision", {})
            old_revision = revision.get("old")
            new_revision = revision.get("new")

            is_new_page = change.get("type") == "new"

            if not new_revision:
                continue

            if not is_new_page and not old_revision:
                continue

            username = change.get("user", "")
            title = change.get("title", "")

            # 1. Edição dentro da janela de teste iniciada por filtro.
            # Tem prioridade sobre uma observação comum para manter os botões
            # próprios do teste disponíveis no post desta edição.
            test_case_id = change.get("_abuse_filter_test_case_id")
            test_case = get_abuse_filter_test_case(test_case_id) if test_case_id else None
            if test_case_id and test_case and not test_case.get("stopped"):
                remaining = change.get("_abuse_filter_test_remaining")
                trigger_reason = test_case.get("trigger_reason") or "filtro de abuso"
                active_observation = get_observation(username)
                alert_kind = (
                    "abuse_filter_test_observed"
                    if active_observation else "abuse_filter_test"
                )
                if active_observation:
                    trigger_reason = active_observation.get("reason") or trigger_reason
                test_observation = {
                    "reason": (
                        f"Observação de teste após {trigger_reason}"
                        + (f" — {remaining} edição(ões) restante(s)" if remaining is not None else "")
                    )
                }
                message = format_observed_message(change, test_observation)
                telegram_queue.put(
                    tracked_queue_item(
                        change,
                        message,
                        f"Observação de teste: {username}",
                        alert_kind=alert_kind
                    )
                )
                print("🧪 Edição na janela de teste:", username, "|", title)
                continue

            # 2. Conta observada
            observation = get_observation(
                username
            )

            if observation:
                message = format_observed_message(
                    change,
                    observation
                )

                telegram_queue.put(
                    tracked_queue_item(
                        change,
                        message,
                        f"Conta observada: {username}",
                        alert_kind="observed"
                    )
                )

                print(
                    "🔎 Edição de conta observada:",
                    username,
                    "|",
                    title
                )
                continue

            # 3. Página vigiada
            if is_watched_page(title):
                # Vigilância explícita prevalece sobre o filtro de administradores.
                # Edições bot já são descartadas antes deste ponto.
                message = format_watched_message(
                    change
                )

                telegram_queue.put(
                    tracked_queue_item(
                        change,
                        message,
                        title,
                        alert_kind="watched"
                    )
                )

                print(
                    "👁 Edição em página vigiada:",
                    title
                )
                continue

            # 4. Conta temporariamente ignorada
            # A observação e a página vigiada têm prioridade.
            ignored = get_ignored_user(username)

            if ignored:
                print(
                    "🙈 Edição ignorada temporariamente:",
                    username,
                    "|",
                    title
                )
                continue

            # 5. Filtro normal de conta
            if not should_evaluate_user(
                username
            ):
                continue

            # 5–6. Classificação.
            # Criações de página não podem usar Revert Risk: a própria
            # documentação do modelo exclui a primeira revisão de uma página.
            # Elas seguem por uma avaliação heurística local independente.
            cope_b = None
            if is_new_page:
                diff = get_new_revision_content(
                    new_revision
                )
                result = analyze_new_page(
                    change,
                    diff
                )
                print(
                    "🆕 Risco heurístico de página nova:",
                    f"{result['score']:.1%}",
                    "|",
                    title
                )
                # CoPE-B também pode autorizar a postagem independentemente
                # do escore heurístico da criação de página.
                cope_b = get_cope_b_assessment(change, diff)
            else:
                revert_risk = get_revert_risk(
                    new_revision
                )

                if revert_risk is None:
                    continue

                print(
                    "🤖 Revert Risk:",
                    f"{revert_risk:.1%}",
                    "|",
                    title
                )

                diff = get_revision_diff(
                    old_revision,
                    new_revision
                )

                formatting = routine_formatting_only(diff)
                if formatting:
                    print("🧩 Alteração de formatação ignorada:", formatting, "|", title)
                    continue

                result = analyze_vandalism(
                    change,
                    diff,
                    revert_risk
                )
                # Para detectar positivos do CoPE-B abaixo de qualquer
                # limiar do Revert Risk, avaliar todas as edições elegíveis.
                cope_b = get_cope_b_assessment(change, diff)

                if (
                    revert_risk < REVERT_RISK_THRESHOLD
                    and not (isinstance(cope_b, dict) and cope_b.get("label") == "1")
                ):
                    continue

            print(
                "📊 Score final:",
                f"{result['score']:.1%}",
                "|",
                title
            )

            if result.get("benign_reduction"):
                print(
                    "🧩 Redutor benigno:",
                    result["benign_reduction"].get("reason"),
                    "| fator",
                    result["benign_reduction"].get("factor"),
                    "|",
                    title
                )

            if result.get("context_adjustment"):
                adjustment = result["context_adjustment"]
                print(
                    "💬 Ajuste contextual:",
                    adjustment.get("reason"),
                    "| multiplicador",
                    adjustment.get("multiplier"),
                    "| acréscimo",
                    adjustment.get("additive"),
                    "|",
                    title
                )

            # A fila wiki tem critérios próprios (>80% de Revert Risk ou
            # CoPE-B positivo). Não a condicionar ao limiar de alerta do
            # Telegram. A fila aplica sua própria triagem de edições rotineiras.
            enqueue_high_risk_candidate(change, result, diff, cope_b=cope_b)

            cope_b_positive = isinstance(cope_b, dict) and cope_b.get("label") == "1"
            if result["score"] >= VANDALISM_THRESHOLD or cope_b_positive:
                if cope_b_positive and result["score"] < VANDALISM_THRESHOLD:
                    print(
                        "🧪 Edição incluída por CoPE-B positivo, independentemente do risco:",
                        title,
                        "| Revert Risk:",
                        f"{result.get('revert_risk', 0.0):.1%}" if result.get("revert_risk") is not None else "indisponível",
                    )

                if result["score"] >= 0.98:
                    high_score_case = start_abuse_filter_test_observation(
                        username,
                        "score≥98%",
                        new_revision,
                        trigger_revision_id=new_revision,
                        trigger_reason="escore final de risco ≥98%",
                    )
                    if high_score_case:
                        change["_abuse_filter_test_case_id"] = high_score_case["case_id"]
                        change["_abuse_filter_test_trigger"] = True
                        print(
                            "🧪 Observação teste iniciada por escore ≥98%:",
                            username,
                            "| revisão:",
                            new_revision,
                            "| próximas edições:",
                            high_score_case.get("remaining", ABUSE_FILTER_TEST_EDIT_LIMIT),
                        )

                prior_history = previous_alert_history(
                    username, _event_revision_timestamp(change, fallback_to_now=False)
                )
                message = format_message(
                    change,
                    result,
                    cope_b=cope_b,
                    prior_history=prior_history,
                )

                telegram_queue.put(
                    tracked_queue_item(
                        change,
                        message,
                        title,
                        stats_payload={
                            "score": result["score"],
                            "diff_added": diff.get("added", "")[:MAX_DIFF_CHARS],
                            "diff_removed": diff.get("removed", "")[:MAX_DIFF_CHARS],
                            "risk_reasons": result.get("reason", ""),
                            "revert_risk": result[
                                "revert_risk"
                            ],
                            "cope_b": cope_b,
                            "prior_history": prior_history,
                            "is_new_page": is_new_page,
                            "new_page_legitimacy": result.get("new_page_legitimacy"),
                            "raw_score": result.get("raw_score"),
                            "byte_delta": ((change.get("length") or {}).get("new", 0) - (change.get("length") or {}).get("old", 0) if isinstance(change.get("length"), dict) and isinstance((change.get("length") or {}).get("new"), int) and isinstance((change.get("length") or {}).get("old"), int) else None),
                        }
                    )
                )

        except Exception as e:
            record_status_operation("analysis_error", "Falha no processamento de uma edição")
            print(
                "❌ Erro análise:",
                safe_exception(e)
            )

        finally:
            analysis_queue.task_done()


# =========================================================
# COMANDOS
# =========================================================

def commands_message():
    return (
        "🤖 Comandos disponíveis\n\n"
        "📌 Consulta e acompanhamento\n"
        "👤 /conta Usuário — consulta uma conta.\n"
        "🕒 /pendentes — mostra alertas ainda pendentes.\n"
        "🏷 /falsospositivos — lista os falsos positivos aguardando ajuste; não exige ID.\n"
        "🔎 /falsonegativo ID ou LINK — registra uma revisão que o detector deixou passar.\n"
        "🧪 /falsosnegativos — mostra a base de calibração de falsos negativos.\n"
        "📡 /status — mostra o estado do bot.\n"
        "📢 /comunicado texto — publica um comunicado no Status; /limparcomunicado remove.\n"
        "📊 /padroes — padrões estruturais.\n"
        "🧠 /aprendizado — base de treinamento.\n"
        "📈 /validacao — desempenho retrospectivo.\n"
        "🔎 /analisepadrao <revid> — análise experimental de revisão arquivada.\n"
        "⏸ /pausarwiki — pausa toda escrita automatizada na Wikipédia em português.\n"
        "▶️ /reiniciarwiki — retoma toda escrita automatizada na Wikipédia em português.\n"
        "⏸ /pausarteste — alias legado: pausa somente a lista de alto risco na ptwiki.\n"
        "▶️ /reiniciarteste — alias legado: retoma somente a lista de alto risco na ptwiki.\n\n"
        "👁 Vigilância de páginas\n"
        "👁 /vigiar Página — vigia uma página permanentemente.\n"
        "🙈 /desvigiar Página — encerra a vigilância.\n"
        "📋 /vigiadas — lista páginas vigiadas, inclusive temporárias.\n\n"
        "🔎 Observação de contas\n"
        "🔎 /observar Usuário — observa uma conta por 6 horas.\n"
        "⛔ /desobservar Usuário — encerra a observação.\n"
        "📋 /observadas — lista contas observadas.\n\n"
        "🙈 Exclusão temporária do detector\n"
        "🙈 /ignorar Usuário — ignora a conta por 6 horas no detector normal.\n"
        "👀 /designorar Usuário — volta a considerar a conta.\n"
        "📋 /ignoradas — lista contas temporariamente ignoradas.\n\n"
        "🛡 Filtros de abuso\n"
        "🛡 /vigiarfiltro ID — vigia um filtro.\n"
        "🛑 /desvigiarfiltro ID — encerra a vigilância do filtro.\n"
        "📋 /filtros — lista filtros vigiados.\n\n"
        "🧹 Manutenção\n"
        "🧹 /revisarpendentes — revisa imediatamente os alertas pendentes.\n"
        "✅ /resolverfalso ID ou LINK — marca como concluído o ajuste de um falso positivo.\n"
        "✅ /resolverfalsonegativo ID — marca como concluído o ajuste de um falso negativo.\n\n"
        "🔒 /visibilidade — lista retiradas e configura avisos de sumários ocultados.\n"
        "✅ /visto ID — dá baixa em um caso. /visto demais — dá baixa em lote, preservando sumários ocultados. Comandos privados para administradores.\n\n"
        "ℹ️ /start — apresentação do bot.\n"
        "📖 /comandos — mostra esta lista.\n\n"
        "🔐 Comandos que alteram o estado do bot e /revisarpendentes "
        "devem ser publicados diretamente no canal configurado."
    )



def telegram_person_display_name(user):
    if not isinstance(user, dict):
        return None

    first_name = str(user.get("first_name") or "").strip()
    last_name = str(user.get("last_name") or "").strip()
    full_name = " ".join(part for part in (first_name, last_name) if part).strip()

    if full_name:
        return full_name

    username = str(user.get("username") or "").strip()
    if username:
        return f"@{username}"

    return None


def observation_actor_from_channel_post(message):
    # Em posts assinados de canal, o Telegram pode fornecer author_signature.
    # Em algumas situações também há um objeto `from` identificável.
    actor = telegram_person_display_name(message.get("from") or {})
    if actor:
        return actor

    signature = str(message.get("author_signature") or "").strip()
    if signature:
        return signature

    return None


def parse_revision_reference(value):
    """Accept a revision ID or a pt.wikipedia edit/revision URL."""
    raw = str(value or "").strip()
    if not raw:
        raise ValueError("informe o ID ou o link da revisão")

    if raw.isdigit():
        return int(raw)

    # Accept only Portuguese Wikipedia links when a URL is supplied.
    try:
        parsed = urlparse(raw)
    except Exception:
        parsed = None

    if parsed and parsed.scheme in ("http", "https"):
        host = (parsed.hostname or "").casefold()
        if host not in ("pt.wikipedia.org", "www.pt.wikipedia.org"):
            raise ValueError("o link deve ser da Wikipédia em português")

        qs = parse_qs(parsed.query)
        for key in ("diff", "oldid"):
            values = qs.get(key) or []
            if values:
                candidate = str(values[0]).strip()
                if candidate.isdigit():
                    return int(candidate)

        # Also accept /wiki/Special:Diff/123 and localized variants that end in /123.
        m = re.search(r"/(?:Special:Diff|Especial:Diff|Especial:Diferenças?)/([0-9]+)(?:/|$)", parsed.path, re.I)
        if m:
            return int(m.group(1))

    raise ValueError("não consegui identificar o ID da revisão; use um número ou um link com oldid=/diff=")


def process_telegram_command(message, from_channel=False):
    text = message.get("text", "").strip()

    if not text.startswith("/"):
        return

    chat = message.get("chat", {})
    chat_id = chat.get("id")

    if not chat_id:
        return

    first_part, *remaining = text.split(
        maxsplit=1
    )

    command = (
        first_part
        .split("@")[0]
        .lower()
    )

    print(
        "📨 Comando Telegram recebido:", command,
        "| origem:", "channel_post" if from_channel else "message",
        "| chat:", chat.get("type", "desconhecido"),
    )

    argument = (
        remaining[0].strip()
        if remaining
        else ""
    )

    if command in ("/visibilidade", "/visto"):
        if not from_channel and chat.get("type") == "private":
            process_visibility_command(message, argument, mark_seen=command == "/visto")
        return

    if command in ("/padroes", "/aprendizado", "/analisepadrao", "/validacao"):
        if not is_target_channel(chat):
            send_telegram_message("Consulta disponível no canal configurado.", chat_id=chat_id)
            return
        process_pattern_command(command, argument, chat_id)
        return

    # Barreira central para comandos que alteram estado. As verificações
    # específicas existentes em cada comando permanecem como defesa em
    # profundidade, mas um novo caminho não deve conseguir contorná-las.
    mutating_commands = {
        "/observar",
        "/desobservar",
        "/ignorar",
        "/designorar",
        "/vigiar",
        "/desvigiar",
        "/vigiarfiltro",
        "/desvigiarfiltro",
        "/revisarpendentes",
        "/resolverfalso",
        "/falsonegativo",
        "/resolverfalsonegativo",
        "/pausarwiki",
        "/reiniciarwiki",
        "/comunicado",
        "/limparcomunicado",
        "/pausarteste",
        "/reiniciarteste",
    }

    if command in mutating_commands and (
        not from_channel or not is_target_channel(chat)
    ):
        send_telegram_message(
            "⚠️ Este comando administrativo deve ser publicado diretamente no canal configurado.",
            chat_id=chat_id,
        )
        return

    if command in ("/comunicado", "/limparcomunicado"):
        if command == "/comunicado" and not (1 <= len(argument) <= STATUS_NOTICE_LIMIT):
            send_telegram_message(f"Use /comunicado seguido do texto público (até {STATUS_NOTICE_LIMIT} caracteres).", chat_id=chat_id)
        elif command == "/limparcomunicado" and argument:
            send_telegram_message("Use /limparcomunicado sem argumentos.", chat_id=chat_id)
        else:
            try:
                set_wiki_status_notice(argument)
            except Exception as exc:
                print("⚠️ Falha ao preparar comunicado:", safe_exception(exc))
                send_telegram_message("Não foi possível confirmar o enfileiramento do comunicado. Tente novamente.", chat_id=chat_id)
                return
            response = "Comunicado salvo." if argument else "Comunicado removido."
            send_telegram_message(response + " A atualização pública do Status entrou na fila de escrita.", chat_id=chat_id)
        return

    if command in ("/pausarwiki", "/reiniciarwiki"):
        try:
            pause = command == "/pausarwiki"
            set_wiki_writing_paused(pause)
            send_telegram_message(
                "⏸ Toda escrita automatizada na Wikipédia em português foi pausada. As filas foram preservadas."
                if pause else
                "▶️ Toda escrita automatizada na Wikipédia em português foi retomada; filas e limites permanecem ativos.",
                chat_id=chat_id,
            )
        except Exception as exc:
            send_telegram_message("❌ Não foi possível alterar escrita wiki: " + safe_exception(exc), chat_id=chat_id)
        return

    if command in ("/pausarteste", "/reiniciarteste"):
        try:
            pause = command == "/pausarteste"
            set_high_risk_writing_paused(pause)
            send_telegram_message(
                "⏸ Lista de alto risco da ptwiki pausada. A fila foi preservada; os demais relatórios não foram afetados."
                if pause else
                "▶️ Lista de alto risco da ptwiki retomada. A fila e o intervalo mínimo de 121 segundos foram preservados.",
                chat_id=chat_id,
            )
        except Exception as exc:
            send_telegram_message("❌ Não foi possível alterar a lista de alto risco da ptwiki: " + safe_exception(exc), chat_id=chat_id)
        return

    if command == "/start":
        send_telegram_message(
            (
                "🤖 Monitor da Wikipédia "
                "em português.\n\n"
                "Use /comandos."
            ),
            chat_id=chat_id
        )
        return

    if command == "/comandos":
        send_telegram_message(
            commands_message(),
            chat_id=chat_id
        )
        return

    if command == "/pendentes":
        items = get_pending_posted_edits()
        pending_text, pending_markup = build_pending_page(items, page=0)
        send_telegram_message(
            pending_text,
            chat_id=chat_id,
            parse_mode="HTML",
            reply_markup=pending_markup,
        )
        return

    if command == "/falsonegativo":
        if not argument:
            send_telegram_message("Uso: /falsonegativo ID_OU_LINK_DA_REVISÃO", chat_id=chat_id)
            return
        try:
            rid = parse_revision_reference(argument)
            actor = observation_actor_from_channel_post(message) or "administrador do canal"
            item = register_false_negative(rid, actor)
            rr = item.get("revert_risk")
            rr_text = f"{rr:.0%}" if isinstance(rr, (int, float)) else "indisponível"
            signals = item.get("promotional_signals") or []
            signal_text = "\n".join("• " + html.escape(x) for x in signals) if signals else "• Nenhum novo sinal contextual ativado"
            send_telegram_message("🔎 <b>Falso negativo registrado para calibração</b>\n\n" + f"📝 {html.escape(item['title'])}\n👤 {html.escape(item['username'])}\n🆔 Revisão: {rid}\n🆕 Página nova: {'sim' if item.get('is_new_page') else 'não'}\n🤖 Revert Risk: {rr_text}\n\nSinais atuais:\n{signal_text}\n\nO caso foi salvo para testar ajustes futuros do detector.", chat_id=chat_id, parse_mode="HTML")
        except Exception as e:
            send_telegram_message("❌ Não foi possível registrar o falso negativo: " + html.escape(safe_exception(e)), chat_id=chat_id, parse_mode="HTML")
        return

    if command == "/falsosnegativos":
        with false_negatives_lock:
            pending=sorted((dict(x) for x in false_negatives.values() if not x.get("resolved_at")), key=lambda x: float(x.get("reported_at",0)))
        m=false_negative_metrics()
        lines=["🔎 <b>Base de falsos negativos</b>","",f"Total registrado: {m['total']}",f"Ajustados: {m['resolved']}",f"Aguardando ajuste: {m['unresolved']}"]
        for x in pending[:20]:
            lines += ["", f"• {html.escape(x.get('title') or '')} — revisão {x.get('revision_id')}", f"  /resolverfalsonegativo {x.get('revision_id')}"]
        send_telegram_message("\n".join(lines), chat_id=chat_id, parse_mode="HTML")
        return

    if command == "/resolverfalsonegativo":
        if not argument:
            send_telegram_message("Uso: /resolverfalsonegativo ID_DA_REVISÃO", chat_id=chat_id); return
        try: key=str(int(argument.strip()))
        except Exception:
            send_telegram_message("❌ ID de revisão inválido.", chat_id=chat_id); return
        with false_negatives_lock:
            item=false_negatives.get(key)
            if item and not item.get("resolved_at"):
                actor=observation_actor_from_channel_post(message) or "administrador do canal"
                item["resolved_at"]=time.time(); item["resolved_by"]=actor
            else: actor=None
        if not item:
            send_telegram_message("❌ Falso negativo não encontrado.", chat_id=chat_id); return
        if actor is None:
            send_telegram_message("ℹ️ Este falso negativo já foi marcado como ajustado.", chat_id=chat_id); return
        save_false_negatives()
        send_telegram_message("✅ <b>Falso negativo revisado</b>\n\n" + f"📝 {html.escape(item.get('title') or '')}\n🆔 Revisão: {item.get('revision_id')}\n🛠 Revisão concluída por: {html.escape(actor)}\n\nO caso permanece na base histórica de calibração.", chat_id=chat_id, parse_mode="HTML")
        return

    if command == "/falsospositivos":
        # Consulta simples: NÃO exige ID, página ou qualquer complemento.
        try:
            with false_positives_lock:
                items = [
                    dict(item)
                    for item in false_positives.values()
                    if not item.get("resolved_at")
                ]

            def _fp_time(item):
                try:
                    return float(item.get("marked_at") or 0)
                except (TypeError, ValueError):
                    return 0.0

            items.sort(key=_fp_time)

            if not items:
                response_text = (
                    "🏷 <b>Falsos positivos</b>\n\n"
                    "✅ Nenhum falso positivo aguardando ajuste."
                )
            else:
                lines = [
                    "🏷 <b>Falsos positivos aguardando ajuste</b>",
                    "",
                    f"Total: {len(items)}",
                ]
                for item in items[:20]:
                    revision_id = item.get("revision_id")
                    title = html.escape(str(item.get("title") or "Sem título"))
                    lines.extend([
                        "",
                        f"• <b>{title}</b>",
                        f'  🆔 <a href="https://pt.wikipedia.org/w/index.php?diff={revision_id}">{revision_id}</a>',
                        f"  Após o ajuste: <code>/resolverfalso {revision_id}</code>",
                    ])
                if len(items) > 20:
                    lines.extend(["", f"… e mais {len(items) - 20} caso(s)."])
                response_text = "\n".join(lines)

            sent = send_telegram_message(
                response_text,
                chat_id=chat_id,
                parse_mode="HTML"
            )
            if sent is None:
                # Segunda tentativa sem HTML, para que erro de formatação
                # também não deixe o comando sem resposta.
                send_telegram_message(
                    f"Falsos positivos aguardando ajuste: {len(items)}",
                    chat_id=chat_id
                )
        except Exception as exc:
            safe_log(f"Falha direta em /falsospositivos: {exc}")
            send_telegram_message(
                "⚠️ Falha ao consultar falsos positivos. Verifique o log do Railway.",
                chat_id=chat_id
            )
        return

    if command == "/resolverfalso":
        if not argument:
            send_telegram_message(
                "Uso: /resolverfalso ID_OU_LINK_DA_REVISÃO",
                chat_id=chat_id
            )
            return

        try:
            revision_id = parse_revision_reference(argument)
        except ValueError as exc:
            send_telegram_message(
                f"❌ Referência de revisão inválida: {html.escape(str(exc))}",
                chat_id=chat_id
            )
            return

        actor = (
            observation_actor_from_channel_post(message)
            or "administrador do canal"
        )
        item, result = mark_false_positive_fixed(
            revision_id,
            actor
        )

        if result == "not_found":
            send_telegram_message(
                f"❌ Falso positivo não encontrado: {revision_id}",
                chat_id=chat_id
            )
            return

        if result == "already_resolved":
            send_telegram_message(
                f"ℹ️ O falso positivo {revision_id} já estava marcado como resolvido.",
                chat_id=chat_id
            )
            return

        # Tenta também atualizar o post original. A resolução da fila permanece
        # válida mesmo se o Telegram não permitir editar uma mensagem antiga.
        message_id = item.get("telegram_message_id")
        updated = False
        if message_id:
            updated = bool(
                edit_telegram_message(
                    message_id,
                    false_positive_message(item, fixed=True),
                    parse_mode="HTML",
                    reply_markup=None
                )
            )

        original_post_note = ""
        if updated:
            original_post_note = "\n✏️ O aviso original também foi atualizado."
        elif message_id:
            original_post_note = "\nℹ️ Não foi possível atualizar o aviso original."

        send_telegram_message(
            (
                "✅ Falso positivo revisado — ajuste concluído\n\n"
                f'🆔 Revisão: <a href="https://pt.wikipedia.org/w/index.php?diff={revision_id}">{revision_id}</a>\n'
                f"🏷 Reportado por: {telegram_actor_mention(item)}\n"
                f"🛠 Revisão concluída por: {html.escape(str(actor))}\n\n"
                "Obrigado pelo reporte. Este caso foi incorporado ao ciclo "
                "de melhoria do detector e saiu da fila de ajustes pendentes."
                + original_post_note
            ),
            chat_id=chat_id,
            parse_mode="HTML"
        )
        return

    if command == "/revisarpendentes":
        if not from_channel or not is_target_channel(chat):
            send_telegram_message(
                "⚠️ /revisarpendentes deve ser publicado diretamente no canal.",
                chat_id=chat_id,
            )
            return

        threading.Thread(
            target=manual_pending_reconciliation,
            args=(chat_id,),
            daemon=True,
            name="manual-pending-reconciliation",
        ).start()
        return

    if command == "/status":
        cleanup_expired_observations()
        cleanup_expired_temporary_watches()
        cleanup_expired_ignored_users()
        cleanup_posted_edits()

        with stream_lock:
            connected = stream_connected
            last_stream = last_stream_event_at
            last_ptwiki = last_ptwiki_edit_at

        with watchlist_lock:
            permanent_watch_count = len(watched_pages)
        with temporary_watchlist_lock:
            temporary_watch_count = len(temporary_watched_pages)
        watch_count = permanent_watch_count + temporary_watch_count

        with observed_users_lock:
            observed_count = len(
                observed_users
            )

        with ignored_users_lock:
            ignored_count = len(
                ignored_users
            )

        with abuse_filters_lock:
            filter_count = len(
                watched_abuse_filters
            )

        with posted_edits_lock:
            tracked_count = len(
                posted_edits
            )
            pending_count = sum(
                1
                for item in posted_edits.values()
                if not item.get("status")
            )

        false_positive_pending_count = len(
            unresolved_false_positives()
        )

        with detection_stats_lock:
            stats_count = len(
                detection_stats.get(
                    "records",
                    []
                )
            )

        if wikimedia_authenticated:
            auth_text = (
                "autenticada como "
                +
                str(wikimedia_authenticated_user)
            )
        else:
            auth_text = "não autenticada"

        if patrol_visibility_supported is True:
            patrol_text = "disponível"
        elif wikimedia_authenticated:
            patrol_text = "indisponível para esta sessão"
        else:
            patrol_text = "indisponível sem autenticação"

        patrol_right_text = (
            "sim" if "patrol" in wikimedia_rights else "não"
        )
        patrolmarks_right_text = (
            "sim" if "patrolmarks" in wikimedia_rights else "não"
        )
        autopatrol_right_text = (
            "sim" if "autopatrol" in wikimedia_rights else "não"
        )
        confirmed_group_text = (
            "sim" if "confirmed" in wikimedia_groups else "não"
        )
        abuse_right_names = (
            "abusefilter-view",
            "abusefilter-view-private",
            "abusefilter-log",
            "abusefilter-log-detail",
            "abusefilter-log-private",
            "abusefilter-access-protected-vars",
            "abusefilter-protected-vars-log",
        )
        abuse_rights_text = "\n".join(
            f"🔑 Direito {right}: "
            + ("sim" if right in wikimedia_rights else "não")
            for right in abuse_right_names
        )

        if patrol_api_test_ok is True:
            patrol_test_text = "OK"
        elif patrol_api_test_ok is False:
            patrol_test_text = (
                str(patrol_api_test_code or "falhou")
            )
        else:
            patrol_test_text = "não executado"

        stream_status = (
            "🟢 conectado"
            if connected
            else
            "🔴 reconectando"
        )

        wiki_writing_enabled, wiki_queued_edits = wiki_write_status_snapshot()
        high_risk_counts = high_risk_candidate_counts()
        high_risk_waiting = sum(
            high_risk_counts.get(state, 0)
            for state in ("waiting", "verification_deferred")
        )

        send_telegram_message(
            (
                "🤖 Status do bot\n\n"
                f"📦 Versão: {BOT_VERSION}\n"
                + (f"🔧 Build: {BOT_BUILD}\n" if BOT_BUILD != BOT_VERSION else "")
                + "\n"
                f"📡 EventStreams: {stream_status}\n"
                f"🌐 Último evento Wikimedia: "
                f"{format_age(last_stream)}\n"
                f"🇵🇹 Última edição ptwiki: "
                f"{format_age(last_ptwiki)}\n\n"
                f"👶 Idade máxima: "
                f"{MAX_ACCOUNT_AGE_DAYS} dias\n"
                f"✏️ Máximo de edições: "
                f"{MAX_USER_EDITS}\n\n"
                f"👁 Páginas vigiadas: "
                f"{watch_count}\n"
                f"🔎 Contas observadas: "
                f"{observed_count}\n"
                f"🙈 Contas ignoradas: "
                f"{ignored_count}\n"
                f"🛡 Filtros de abuso vigiados: "
                f"{filter_count}\n"
                f"📝 Edições acompanhadas: "
                f"{tracked_count}\n"
                f"🕒 Alertas pendentes: "
                f"{pending_count}\n"
                f"🏷 Falsos positivos aguardando ajuste: "
                f"{false_positive_pending_count}\n"
                f"📌 Resumo prioritário: a cada 2h "
                f"(top 10, 48h; alto risco: 7 dias)\n"
                f"🧹 Reconciliação de pendências: a cada 30 min\n"
                f"📊 Registros estatísticos (90d): "
                f"{stats_count}\n"
                f"🕗 Relatório diário: 20:05 (Brasília)\n"
                f"📝 Escrita na wiki: {'habilitada' if wiki_writing_enabled else 'pausada/desabilitada'}\n"
                f"📚 Edições na fila wiki: {wiki_queued_edits}\n"
                f"⏳ Alto risco ptwiki: modo {PTWIKI_HIGH_RISK_MODE}; {high_risk_waiting} aguardando; "
                f"{'pausado' if high_risk_writing_paused() else 'ativo'}\n"
                f"📄 Páginas registradas para atualização: {len(wiki_pending_pages_snapshot())}\n"
                + ("\n".join("• " + html.escape(t) for t in wiki_pending_pages_snapshot()) + "\n" if wiki_pending_pages_snapshot() else "")
                + f"🔐 Wikimedia: {auth_text}\n"
                f"✅ Patrulhamento: {patrol_text}\n"
                f"🔑 Direito patrol: {patrol_right_text}\n"
                f"🔑 Direito patrolmarks: {patrolmarks_right_text}\n"
                f"🔑 Direito autopatrol: {autopatrol_right_text}\n"
                f"👥 Grupo confirmed: {confirmed_group_text}\n"
                f"🔐 AbuseFilter: consultas usam a sessão autenticada quando disponível\n"
                f"{abuse_rights_text}\n"
                f"🧪 Teste rcprop=patrolled: {patrol_test_text}\n"
                f"🔄 Patrulhamento: lote a cada 50s "
                f"(até ~72 chamadas/h)\n"
                f"⏱ Atualização de status: alvo < 60s\n"
                f"🔒 Monitor de bloqueios: ativo\n"
                f"🛡️ Monitor de proteção de páginas: ativo\n\n"
                f"🔎 Triagem: "
                f"{REVERT_RISK_THRESHOLD:.0%}\n"
                f"🚨 Publicação: "
                f"{VANDALISM_THRESHOLD:.0%}\n\n"
                f"📥 Fila análise: "
                f"{analysis_queue.qsize()}\n"
                f"🔒 Fila bloqueios: "
                f"{block_queue.qsize()}\n"
                f"🛡️ Fila proteções: "
                f"{protection_queue.qsize()}\n"
                f"📤 Fila Telegram: "
                f"{telegram_queue.qsize()}"
            ),
            chat_id=chat_id
        )
        return

    if command == "/conta":
        if not argument:
            send_telegram_message(
                "Uso: /conta Nome",
                chat_id=chat_id
            )
            return

        try:
            account_message, parse_mode = build_account_message(argument)
        except Exception as e:
            print("⚠️ Falha no comando /conta:", safe_exception(e))
            account_message = "⚠️ Erro temporário ao consultar a conta. Tente novamente."
            parse_mode = None

        sent = send_telegram_message(
            account_message,
            chat_id=chat_id,
            parse_mode=parse_mode
        )
        if not sent:
            print("⚠️ /conta: resposta não entregue pelo Telegram; chat_id=", chat_id)
            if parse_mode:
                send_telegram_message(
                    "⚠️ Não foi possível formatar a resposta da conta. Tente novamente.",
                    chat_id=chat_id,
                )
        return

    if command == "/observadas":
        cleanup_expired_observations()
        now = time.time()

        with observed_users_lock:
            items = [
                dict(item)
                for item
                in observed_users.values()
            ]

        if not items:
            send_telegram_message(
                (
                    "🔎 Nenhuma conta está "
                    "sendo observada."
                ),
                chat_id=chat_id
            )
            return

        items.sort(
            key=lambda x:
            x.get("expires_at", 0)
        )

        lines = []

        for item in items:
            remaining_time = (
                item["expires_at"]
                -
                now
            )

            lines.append(
                (
                    f"• {user_contributions_link_html(item['username'])}\n"
                    f"  ⏳ "
                    f"{format_remaining(remaining_time)}"
                    + (
                        f"\n  📌 {html.escape(str(item.get('reason')))}"
                        if item.get('reason')
                        else ""
                    )
                )
            )

        send_telegram_message(
            (
                "🔎 Contas observadas:\n\n"
                +
                "\n\n".join(lines)
            ),
            chat_id=chat_id,
            parse_mode="HTML"
        )
        return

    if command == "/observar":
        if (
            not from_channel
            or
            not is_target_channel(chat)
        ):
            send_telegram_message(
                (
                    "⚠️ /observar deve ser publicado "
                    "diretamente no canal."
                ),
                chat_id=chat_id
            )
            return

        username_input = argument.strip()

        if not username_input:
            send_telegram_message(
                (
                    "Uso:\n"
                    "/observar Usuário\n\n"
                    "Para nomes com espaços, use _."
                ),
                chat_id=chat_id
            )
            return

        reason = ""

        canonical_username = normalize_username(
            username_input
        )

        if not canonical_username:
            send_telegram_message(
                (
                    "❌ Conta não encontrada: "
                    f"{username_input}"
                ),
                chat_id=chat_id
            )
            return

        observation_actor = observation_actor_from_channel_post(message)
        # Apenas @username verificável permite menção; assinatura textual não é identidade autenticada.
        observer_mention = observation_actor if observation_actor and re.fullmatch(r"@[A-Za-z0-9_]{5,32}", observation_actor) else None
        if observe_user(
            canonical_username,
            reason,
            observer_mention=observer_mention,
        ):
            observation_actor = observation_actor_from_channel_post(message)
            observation_actor_line = (
                f"\n👮 Colocada em observação por {html.escape(observation_actor)}"
                if observation_actor
                else ""
            )

            send_telegram_message(
                (
                    "🔎 Conta colocada em observação\n\n"
                    f'👤 <a href="{html.escape(user_contributions_url(canonical_username), quote=True)}">'
                    f"{html.escape(canonical_username)}</a>\n"
                    f"⏳ Duração: 6 horas"
                    f"{observation_actor_line}\n\n"
                    "Toda edição desta conta será "
                    "publicada no canal durante "
                    "esse período."
                ),
                chat_id=chat_id,
                parse_mode="HTML",
                reply_markup=reversible_action_markup(
                    "unobserve",
                    canonical_username,
                    "⛔ Desobservar",
                ),
            )
        else:
            send_telegram_message(
                (
                    "❌ Não foi possível salvar "
                    "a observação."
                ),
                chat_id=chat_id
            )
        return

    if command == "/desobservar":
        if (
            not from_channel
            or
            not is_target_channel(chat)
        ):
            send_telegram_message(
                (
                    "⚠️ /desobservar deve ser publicado "
                    "diretamente no canal."
                ),
                chat_id=chat_id
            )
            return

        if not argument:
            send_telegram_message(
                "Uso: /desobservar Usuário",
                chat_id=chat_id
            )
            return

        canonical_username = (
            normalize_username(argument)
            or
            argument
        )

        success, removed = (
            stop_observing_user(
                canonical_username
            )
        )

        if not success:
            response_text = (
                "❌ Erro ao salvar alteração."
            )
        elif not removed:
            response_text = (
                f"ℹ️ {user_contributions_link_html(canonical_username)} "
                "não estava em observação."
            )
        else:
            response_text = (
                "⛔ Observação encerrada\n\n"
                f"👤 {user_contributions_link_html(canonical_username)}"
            )

        reply_markup = None
        if success and removed:
            reply_markup = reversible_action_markup(
                "observe",
                canonical_username,
                "🔎 Observar novamente (6h)",
            )

        send_telegram_message(
            response_text,
            chat_id=chat_id,
            parse_mode="HTML",
            reply_markup=reply_markup,
        )
        return

    if command == "/ignoradas":
        cleanup_expired_ignored_users()
        now = time.time()

        with ignored_users_lock:
            items = [
                dict(item)
                for item
                in ignored_users.values()
            ]

        if not items:
            send_telegram_message(
                (
                    "🙈 Nenhuma conta está "
                    "temporariamente ignorada."
                ),
                chat_id=chat_id
            )
            return

        items.sort(
            key=lambda x:
            x.get("expires_at", 0)
        )

        lines = []

        for item in items:
            remaining_time = (
                item["expires_at"]
                -
                now
            )

            lines.append(
                (
                    f"• {user_contributions_link_html(item['username'])} — "
                    f"{format_remaining(remaining_time)} restantes"
                )
            )

        send_telegram_message(
            (
                "🙈 Contas temporariamente ignoradas:\n\n"
                +
                "\n".join(lines)
            ),
            chat_id=chat_id,
            parse_mode="HTML"
        )
        return

    if command == "/ignorar":
        if (
            not from_channel
            or
            not is_target_channel(chat)
        ):
            send_telegram_message(
                (
                    "⚠️ /ignorar deve ser publicado "
                    "diretamente no canal."
                ),
                chat_id=chat_id
            )
            return

        if not argument:
            send_telegram_message(
                "Uso: /ignorar Nome",
                chat_id=chat_id
            )
            return

        canonical_username = normalize_username(
            argument
        )

        if not canonical_username:
            send_telegram_message(
                (
                    "❌ Conta não encontrada: "
                    f"{argument}"
                ),
                chat_id=chat_id
            )
            return

        if ignore_user(canonical_username):
            send_telegram_message(
                (
                    "🙈 Conta temporariamente ignorada\n\n"
                    f"👤 {user_contributions_link_html(canonical_username)}\n"
                    "⏳ Duração: 6 horas\n\n"
                    "As edições desta conta não serão "
                    "avaliadas pelo detector normal de "
                    "vandalismo durante esse período.\n\n"
                    "ℹ️ Contas observadas e páginas "
                    "vigiadas continuam tendo prioridade."
                ),
                chat_id=chat_id,
                parse_mode="HTML",
                reply_markup=reversible_action_markup(
                    "unignore",
                    canonical_username,
                    "👀 Deixar de ignorar",
                ),
            )
        else:
            send_telegram_message(
                (
                    "❌ Não foi possível salvar "
                    "a conta ignorada."
                ),
                chat_id=chat_id
            )
        return

    if command == "/designorar":
        if (
            not from_channel
            or
            not is_target_channel(chat)
        ):
            send_telegram_message(
                (
                    "⚠️ /designorar deve ser publicado "
                    "diretamente no canal."
                ),
                chat_id=chat_id
            )
            return

        if not argument:
            send_telegram_message(
                "Uso: /designorar Nome",
                chat_id=chat_id
            )
            return

        canonical_username = (
            normalize_username(argument)
            or
            argument.replace("_", " ").strip()
        )

        success, removed = stop_ignoring_user(
            canonical_username
        )

        if not success:
            response_text = (
                "❌ Erro ao salvar alteração."
            )
        elif not removed:
            response_text = (
                f"ℹ️ {user_contributions_link_html(canonical_username)} "
                "não estava na lista de ignoradas."
            )
        else:
            response_text = (
                "👀 Conta removida da lista de ignoradas\n\n"
                f"👤 {user_contributions_link_html(canonical_username)}\n\n"
                "As próximas edições voltarão a seguir "
                "o fluxo normal de análise."
            )

        reply_markup = None
        if success and removed:
            reply_markup = reversible_action_markup(
                "ignore",
                canonical_username,
                "🙈 Ignorar novamente (6h)",
            )

        send_telegram_message(
            response_text,
            chat_id=chat_id,
            parse_mode="HTML",
            reply_markup=reply_markup,
        )
        return

    if command == "/vigiadas":
        cleanup_expired_temporary_watches()
        now = time.time()
        with watchlist_lock:
            permanent_pages = sorted(watched_pages, key=str.lower)
        with temporary_watchlist_lock:
            temporary_items = sorted(
                [dict(item) for item in temporary_watched_pages.values()],
                key=lambda x: x.get("title", "").lower(),
            )

        if not permanent_pages and not temporary_items:
            response_text = "👁 Nenhuma página está sendo vigiada."
        else:
            lines = [f"• {page}" for page in permanent_pages]
            for item in temporary_items:
                remaining = item.get("expires_at", 0) - now
                lines.append(
                    f"• {item.get('title')} — temporária, {format_remaining(remaining)} restantes"
                )
            response_text = "👁 Páginas vigiadas:\n\n" + "\n".join(lines)

        send_telegram_message(response_text, chat_id=chat_id)
        return

    if command in (
        "/vigiar",
        "/desvigiar"
    ):
        if (
            not from_channel
            or
            not is_target_channel(chat)
        ):
            send_telegram_message(
                (
                    "⚠️ Este comando deve ser "
                    "publicado diretamente no canal."
                ),
                chat_id=chat_id
            )
            return

        if not argument:
            send_telegram_message(
                (
                    f"Uso: {command} "
                    "Nome da página"
                ),
                chat_id=chat_id
            )
            return

        title = normalize_page_title(argument)

        if not title:
            send_telegram_message(
                "❌ Página não encontrada.",
                chat_id=chat_id
            )
            return

        if command == "/vigiar":
            success, added = add_watched_page(
                title
            )

            if not success:
                response_text = (
                    "❌ Erro ao salvar watchlist."
                )
            elif not added:
                response_text = (
                    f"👁 {telegram_page_link_html(title)} já está "
                    "sendo vigiada."
                )
            else:
                response_text = (
                    f"👁 {telegram_page_link_html(title)} adicionada "
                    "à vigilância."
                )

        else:
            success, removed = (
                remove_any_watched_page(title)
            )

            if not success:
                response_text = (
                    "❌ Erro ao salvar watchlist."
                )
            elif not removed:
                response_text = (
                    f"🙈 {title} não estava "
                    "sendo vigiada."
                )
            else:
                response_text = (
                    f"🙈 {title} removida "
                    "da vigilância."
                )

        reply_markup = None
        if success:
            if command == "/vigiar" and added:
                reply_markup = reversible_action_markup(
                    "unwatch",
                    title,
                    "🙈 Desvigiar",
                )
            elif command == "/desvigiar" and removed:
                reply_markup = reversible_action_markup(
                    "watch_perm",
                    title,
                    "👁 Vigiar novamente",
                )

        send_telegram_message(
            response_text,
            chat_id=chat_id,
            parse_mode="HTML" if command == "/vigiar" else None,
            reply_markup=reply_markup,
        )
        return

    if command == "/filtros":
        with abuse_filters_lock:
            filters = [
                dict(item)
                for item
                in watched_abuse_filters.values()
            ]

        filters.sort(
            key=lambda x:
            x["filter_id"]
        )

        if not filters:
            response_text = (
                "🛡 Nenhum filtro de abusos "
                "está sendo vigiado."
            )
        else:
            lines = []

            for item in filters:
                filter_id = item["filter_id"]
                description = item.get(
                    "description"
                )

                if description:
                    lines.append(
                        f"• {filter_id} — {description}"
                    )
                else:
                    lines.append(
                        f"• {filter_id}"
                    )

            response_text = (
                "🛡 Filtros de abusos vigiados:\n\n"
                +
                "\n".join(lines)
            )

        send_telegram_message(
            response_text,
            chat_id=chat_id
        )
        return

    if command == "/vigiarfiltro":
        if (
            not from_channel
            or
            not is_target_channel(chat)
        ):
            send_telegram_message(
                (
                    "⚠️ /vigiarfiltro deve ser publicado "
                    "diretamente no canal."
                ),
                chat_id=chat_id
            )
            return

        filter_id = normalize_filter_id(
            argument
        )

        if not filter_id:
            send_telegram_message(
                (
                    "Uso: /vigiarfiltro ID\n"
                    "Exemplo: /vigiarfiltro 69"
                ),
                chat_id=chat_id
            )
            return

        success, added, info = add_abuse_filter(
            filter_id
        )

        if (
            not success
            and info
            and info.get("private")
        ):
            response_text = (
                f"🔒 Filtro {filter_id} é privado\n"
                "Não adicionado. Filtros privados não podem ser "
                "adicionados à vigilância com base nos direitos atuais "
                "da conta TelesGramBot."
            )
        elif not success:
            response_text = (
                "❌ Não foi possível localizar ou "
                "salvar esse filtro."
            )
        elif not added:
            response_text = (
                f"🛡 O filtro {filter_id} "
                "já está sendo vigiado."
            )
        else:
            description = (
                info.get("description")
                if info
                else None
            )

            response_text = (
                "🛡 Filtro adicionado à vigilância\n\n"
                f"🔢 Filtro: {filter_id}"
            )

            if description:
                response_text += (
                    f"\n📋 {description}"
                )

            response_text += (
                "\n\nNovas ocorrências desse filtro "
                "serão publicadas no canal."
            )

        reply_markup = None
        if success and added:
            reply_markup = reversible_action_markup(
                "unwatch_filter",
                filter_id,
                "🛑 Desvigiar filtro",
            )

        send_telegram_message(
            response_text,
            chat_id=chat_id,
            reply_markup=reply_markup,
        )
        return

    if command == "/desvigiarfiltro":
        if (
            not from_channel
            or
            not is_target_channel(chat)
        ):
            send_telegram_message(
                (
                    "⚠️ /desvigiarfiltro deve ser "
                    "publicado diretamente no canal."
                ),
                chat_id=chat_id
            )
            return

        filter_id = normalize_filter_id(
            argument
        )

        if not filter_id:
            send_telegram_message(
                "Uso: /desvigiarfiltro ID",
                chat_id=chat_id
            )
            return

        success, removed = remove_abuse_filter(
            filter_id
        )

        if not success:
            response_text = (
                "❌ Erro ao salvar alteração."
            )
        elif not removed:
            response_text = (
                f"ℹ️ O filtro {filter_id} "
                "não estava sendo vigiado."
            )
        else:
            response_text = (
                f"🛑 Filtro {filter_id} "
                "removido da vigilância."
            )

        reply_markup = None
        if success and removed:
            reply_markup = reversible_action_markup(
                "watch_filter",
                filter_id,
                "🛡 Vigiar filtro novamente",
            )

        send_telegram_message(
            response_text,
            chat_id=chat_id,
            reply_markup=reply_markup,
        )
        return


def answer_callback_query(callback_query_id, text=None):
    payload = {"callback_query_id": callback_query_id}
    if text:
        # Evita falha 400 caso título/nome vindo da Wikipédia torne a
        # confirmação maior que o limite aceito pelo Telegram.
        payload["text"] = safe_log_text(text, max_length=180)
    try:
        requests.post(
            f"{TELEGRAM_API}/answerCallbackQuery",
            json=payload,
            timeout=20
        )
    except Exception as e:
        print("⚠️ Erro ao responder callback:", safe_exception(e))


def mark_test_observation_stopped_on_alert(message, callback_data):
    """Atualiza o alerta original e remove o botão já utilizado."""
    if not isinstance(message, dict):
        return False
    original_text = str(message.get("text") or "")
    if not original_text:
        return False

    marker = "🛑 Observação teste parada"
    updated_text = original_text
    if marker not in original_text:
        updated_text = original_text.rstrip() + "\n\n" + marker + "."

    old_markup = message.get("reply_markup") or {}
    rows = []
    for row in old_markup.get("inline_keyboard", []):
        kept = [
            button for button in row
            if not (
                isinstance(button, dict)
                and button.get("callback_data") == callback_data
            )
        ]
        if kept:
            rows.append(kept)

    return edit_telegram_message_in_chat(
        (message.get("chat") or {}).get("id"),
        message.get("message_id"),
        updated_text,
        parse_mode="HTML",
        reply_markup={"inline_keyboard": rows},
    )


def telegram_user_is_channel_admin(user_id):
    """Valida no Telegram se quem clicou é administrador do canal.

    O botão aparece em um canal público, portanto não podemos confiar apenas
    no fato de o callback ter vindo de uma mensagem do canal: qualquer
    assinante consegue tocar em um botão inline.
    """
    try:
        response = requests.get(
            f"{TELEGRAM_API}/getChatMember",
            params={
                "chat_id": TELEGRAM_CHANNEL,
                "user_id": int(user_id),
            },
            timeout=20,
        )

        if response.status_code in (400, 401, 403):
            print(
                "⚠️ Não foi possível validar administrador do canal:",
                response.status_code,
                response.text,
            )
            return False

        response.raise_for_status()
        data = response.json()
        if not data.get("ok"):
            return False

        member = data.get("result", {})
        status = member.get("status")
        return status in ("creator", "administrator")

    except Exception as e:
        print(
            "⚠️ Erro ao validar administrador do Telegram:",
            safe_exception(e),
        )
        # Falha fechada: se não pudermos comprovar a permissão, não
        # alteramos a lista de contas observadas.
        return False


def process_edit_action_callback(callback):
    callback_id = callback.get("id")
    data = callback.get("data", "")

    if data.startswith("pend:"):
        callback_message = callback.get("message") or {}
        callback_chat = callback_message.get("chat") or {}
        clicker = callback.get("from") or {}
        clicker_id = clicker.get("id")

        if is_target_channel(callback_chat):
            if not clicker_id or not telegram_user_is_channel_admin(clicker_id):
                answer_callback_query(
                    callback_id,
                    "Apenas administradores do canal podem navegar nesta lista."
                )
                return

        try:
            page = int(data.split(":", 1)[1])
        except Exception:
            page = 0

        items = get_pending_posted_edits()
        pending_text, pending_markup = build_pending_page(items, page=page)
        ok = edit_telegram_message_in_chat(
            callback_chat.get("id"),
            callback_message.get("message_id"),
            pending_text,
            parse_mode="HTML",
            reply_markup=pending_markup,
        )
        answer_callback_query(
            callback_id,
            "Página atualizada." if ok else "Não foi possível atualizar a página."
        )
        return

    if data.startswith("act:"):
        process_reversible_action_callback(
            callback,
            data.split(":", 1)[1]
        )
        return

    if data.startswith(("abuseobserve:", "stoptestcase:")):
        callback_message = callback.get("message") or {}
        callback_chat = callback_message.get("chat") or {}
        if not is_target_channel(callback_chat):
            answer_callback_query(callback_id, "Este botão só funciona no canal configurado.")
            return
        clicker = callback.get("from") or {}
        clicker_id = clicker.get("id")
        if not clicker_id or not telegram_user_is_channel_admin(clicker_id):
            answer_callback_query(callback_id, "Apenas administradores do canal podem usar este botão.")
            return

        action, case_id = data.split(":", 1)
        test_case = get_abuse_filter_test_case(case_id)
        if not test_case:
            answer_callback_query(callback_id, "Não encontrei esta observação de teste.")
            return
        username = str(test_case.get("username") or "").strip()
        if action == "abuseobserve":
            if not observe_user(username, reason="Observação solicitada no alerta de filtro de abuso"):
                answer_callback_query(callback_id, "Não foi possível observar a conta por 6 horas.")
                return
            answer_callback_query(callback_id, f"{username} em observação por 6 horas.")
            send_telegram_message(
                "🔎 Conta colocada em observação\n\n"
                f"{user_contributions_link_html(username)}\n"
                "⏳ Duração: 6 horas",
                chat_id=TELEGRAM_CHANNEL,
                parse_mode="HTML",
                reply_markup=reversible_action_markup(
                    "unobserve",
                    username,
                    "⛔ Desobservar",
                ),
            )
        else:
            success, stopped = stop_abuse_filter_test_observation(case_id)
            if not success:
                answer_callback_query(callback_id, "Não foi possível parar a observação de teste.")
                return
            actor_name = telegram_person_display_name(clicker) or "administrador do canal"
            answer_callback_query(
                callback_id,
                "Observação teste parada." if stopped else "A observação teste já estava parada.",
            )
            if stopped:
                mark_test_observation_stopped_on_alert(
                    callback_message,
                    f"stoptestcase:{case_id}",
                )
                send_telegram_message(
                    "🛑 Observação de teste encerrada\n\n"
                    f"{user_contributions_link_html(username)}\n"
                    f"👮 Solicitada por: {html.escape(actor_name)}",
                    chat_id=TELEGRAM_CHANNEL,
                    parse_mode="HTML",
                )
        return

    if ":" not in data:
        answer_callback_query(callback_id)
        return

    action, revision_text = data.split(":", 1)
    if action not in ("observe", "watch", "unobserve", "unwatch", "stoptest", "resolve", "falsepos", "unfalsepos"):
        answer_callback_query(callback_id)
        return

    callback_message = callback.get("message") or {}
    callback_chat = callback_message.get("chat") or {}
    if not is_target_channel(callback_chat):
        answer_callback_query(callback_id, "Este botão só funciona no canal configurado.")
        return

    clicker = callback.get("from") or {}
    clicker_id = clicker.get("id")
    if not clicker_id or not telegram_user_is_channel_admin(clicker_id):
        answer_callback_query(callback_id, "Apenas administradores do canal podem usar este botão.")
        return

    with posted_edits_lock:
        record = posted_edits.get(str(revision_text))

    recovery_state = None
    if not record and action == "falsepos":
        try:
            record, recovery_state = get_high_risk_false_positive_record(
                revision_text
            )
        except (TypeError, ValueError, OverflowError):
            record = None
            recovery_state = "not_found"

    if not record:
        if recovery_state == "expired":
            answer_callback_query(
                callback_id,
                "O prazo de 7 dias para marcar falso positivo expirou."
            )
            return
        answer_callback_query(callback_id, "Não encontrei os dados deste alerta.")
        return

    if (
        action == "falsepos"
        and is_verified_high_risk_record(revision_text, record)
        and not high_risk_false_positive_is_available(record)
    ):
        answer_callback_query(
            callback_id,
            "O prazo de 7 dias para marcar falso positivo expirou."
        )
        return

    username = str(record.get("username") or "").strip()
    title = str(record.get("title") or "").strip()
    actor = telegram_person_display_name(clicker)
    actor_html = html.escape(actor) if actor else None

    if action == "stoptest":
        case_id = record.get("abuse_filter_test_case_id")
        if not case_id:
            answer_callback_query(callback_id, "Este post não pertence a uma observação de teste.")
            return
        success, stopped = stop_abuse_filter_test_observation(case_id)
        if not success:
            answer_callback_query(callback_id, "Não foi possível parar a observação de teste.")
            return
        actor_name = actor or "administrador do canal"
        answer_callback_query(
            callback_id,
            "Observação teste parada." if stopped else "A observação teste já estava parada.",
        )
        if stopped:
            mark_test_observation_stopped_on_alert(
                callback_message,
                f"stoptest:{revision_text}",
            )
            send_telegram_message(
                "🛑 Observação de teste encerrada\n\n"
                f"👤 {user_contributions_link_html(username)}\n"
                f"👮 Solicitada por: {html.escape(actor_name)}",
                chat_id=TELEGRAM_CHANNEL,
                parse_mode="HTML",
            )
        return

    if action == "unfalsepos":
        revision_id = int(record.get("revision_id") or revision_text)

        # Responder imediatamente ao Telegram encerra o spinner do botão.
        # A sincronização visual pode levar alguns segundos e não deve manter
        # o callback aberto enquanto editMessageText faz novas tentativas.
        answer_callback_query(
            callback_id,
            "Desmarcando falso positivo…"
        )

        previous_marker = record.get("false_positive_by")
        with false_positives_lock:
            fp = false_positives.get(str(revision_id))
            fp = dict(fp) if isinstance(fp, dict) else None

        legacy_marked = bool(
            record.get("false_positive_at")
            or record.get("false_positive_by")
        )

        if fp and fp.get("resolved_at"):
            send_telegram_message(
                "ℹ️ Este falso positivo já foi encerrado e não pode ser desmarcado.",
                chat_id=TELEGRAM_CHANNEL,
                parse_mode="HTML",
                reply_to_message_id=callback_message.get("message_id"),
            )
            return

        if not fp and not legacy_marked and record.get("status") != "false_positive":
            send_telegram_message(
                "ℹ️ Este alerta não possui marcação de falso positivo ativa.",
                chat_id=TELEGRAM_CHANNEL,
                parse_mode="HTML",
                reply_to_message_id=callback_message.get("message_id"),
            )
            return

        terminal_statuses = {
            "reverted", "self_reverted", "deleted",
            "patrolled", "resolved_no_action"
        }

        # Primeiro calculamos como o post original deve ficar, mas ainda NÃO
        # apagamos false_positives.json nem os marcadores em posted_edits.
        # A remoção só é confirmada depois que o Telegram aceitar a edição.
        current_status = record.get("status")
        effective_status = (
            None if current_status == "false_positive"
            else current_status
        )

        preview_record = dict(record)
        preview_record.pop("false_positive_at", None)
        preview_record.pop("false_positive_by", None)
        preview_record["status"] = effective_status

        if effective_status in ("manual_clean", "manual_vandalism"):
            restored_text = manual_review_telegram_text(preview_record)
            restored_markup = tracked_edit_reply_markup(revision_id, preview_record.get("alert_kind", "normal"), include_resolution_buttons=False)
        elif effective_status in terminal_statuses:
            restored_text = message_with_status(
                preview_record,
                effective_status,
                reverter=preview_record.get("reverted_by")
                if effective_status == "reverted" else None
            )
            restored_markup = tracked_edit_reply_markup(
                revision_id,
                preview_record.get("alert_kind", "normal"),
                include_resolution_buttons=False
            )
        else:
            restored_text = (
                preview_record.get("base_message")
                or message_with_status(preview_record, "pending")
                or ""
            ).rstrip()
            restored_markup = tracked_edit_reply_markup(
                revision_id,
                preview_record.get("alert_kind", "normal"),
                include_resolution_buttons=True
            )

        if not restored_text:
            safe_log(
                f"Não foi possível reconstruir o texto original ao desmarcar "
                f"falso positivo {revision_id}"
            )
            send_telegram_message(
                "⚠️ Não consegui reconstruir o post original. A marcação de falso positivo foi mantida.",
                chat_id=TELEGRAM_CHANNEL,
                parse_mode="HTML",
                reply_to_message_id=callback_message.get("message_id"),
            )
            return

        try:
            restored_ok = edit_telegram_message(
                record.get("message_id"),
                restored_text,
                parse_mode=record.get("parse_mode") or "HTML",
                reply_markup=restored_markup
            )
        except Exception as exc:
            restored_ok = False
            safe_log(
                f"Falha ao restaurar post após desmarcar falso positivo "
                f"{revision_id}: {exc}"
            )

        if not restored_ok:
            # Nada é removido: o próximo clique continua encontrando a
            # marcação ativa e pode tentar novamente.
            send_telegram_message(
                "⚠️ Não consegui atualizar o post original no Telegram. A marcação de falso positivo foi mantida; tente novamente.",
                chat_id=TELEGRAM_CHANNEL,
                parse_mode="HTML",
                reply_to_message_id=callback_message.get("message_id"),
            )
            return

        # Commit lógico somente após a confirmação visual no Telegram.
        with false_positives_lock:
            false_positives.pop(str(revision_id), None)
        save_false_positives()

        with posted_edits_lock:
            live = posted_edits.get(str(revision_id))
            if live:
                live["false_positive_at"] = None
                live["false_positive_by"] = None
                if live.get("status") == "false_positive":
                    live["status"] = None
                live["reply_markup"] = restored_markup
                record = dict(live)
        save_posted_edits()

        # Restaurar a participação nas estatísticas sem perder um resultado
        # terminal que já tenha sido observado.
        try:
            register_detection_stat(
                revision_id,
                record.get("revert_risk"),
                record.get("final_score"),
                record.get("posted_at")
            )
            if effective_status == "reverted":
                mark_detection_stat_reverted(
                    revision_id,
                    record.get("reverted_at") or time.time()
                )
            elif effective_status == "patrolled":
                mark_detection_stat_patrolled(
                    revision_id,
                    record.get("patrolled_at") or time.time()
                )
            elif effective_status in ("resolved_no_action", "manual_clean", "manual_vandalism"):
                mark_detection_stat_resolved_no_action(
                    revision_id,
                    record.get("resolved_at") or time.time()
                )
            elif effective_status == "self_reverted":
                remove_detection_stat(revision_id)
        except Exception as exc:
            safe_log(
                f"Falha ao restaurar estatística após desmarcar falso positivo "
                f"{revision_id}: {exc}"
            )

        with high_risk_archive_lock:
            archived = high_risk_archive.get(str(revision_id))
            if isinstance(archived, dict):
                archived["false_positive_at"] = None
                archived["false_positive_by"] = None
                if archived.get("status") == "false_positive":
                    archived["status"] = effective_status
        save_high_risk_archive()
        queue_high_risk_manual_refresh(revision_id)

        auxiliary_message_id = callback_message.get("message_id")
        if auxiliary_message_id and auxiliary_message_id != record.get("message_id"):
            auxiliary_ok = edit_telegram_message(
                auxiliary_message_id,
                "↩️ Marcação de falso positivo desfeita.",
                parse_mode="HTML",
                reply_markup={"inline_keyboard": []}
            )
            if not auxiliary_ok:
                safe_log(
                    f"Falha ao sincronizar mensagem auxiliar de falso positivo "
                    f"{revision_id}"
                )
        return

    if action == "falsepos":
        revision_id = int(record.get("revision_id") or revision_text)

        if record.get("alert_kind", "normal") != "normal":
            answer_callback_query(
                callback_id,
                "Falso positivo só pode ser marcado em alertas do detector."
            )
            return

        if record.get("status"):
            current_status = record.get("status")

            # Recupera automaticamente registros órfãos de falso positivo
            # que possam ter sido criados antes da gravação na fila.
            if current_status == "false_positive":
                with false_positives_lock:
                    existing_fp = false_positives.get(str(revision_id))

                if not existing_fp:
                    marker_name = record.get("false_positive_by") or actor or "administrador do canal"
                    callback_from = callback.get("from") or {}
                    reporter_user_id = callback_from.get("id")
                    reporter_username = callback_from.get("username")
                    fp_item = register_false_positive(
                        record, marker_name, reporter_user_id, reporter_username
                    )
                    remove_detection_stat(revision_id)

                    edit_telegram_message(
                        record.get("message_id"),
                        false_positive_message(fp_item, fixed=False),
                        parse_mode="HTML",
                        reply_markup=reply_markup_without_resolution_buttons(
                            record.get("reply_markup"), revision_id
                        )
                    )
                    send_telegram_message(
                        (
                            "🏷 <b>Falso positivo encaminhado para verificação.</b>\n"
                            f'🆔 <a href="https://pt.wikipedia.org/w/index.php?diff={revision_id}">{revision_id}</a>\n'
                            f"👤 Marcado por: {html.escape(str(marker_name))}"
                        ),
                        chat_id=TELEGRAM_CHANNEL,
                        parse_mode="HTML",
                        reply_to_message_id=record.get("message_id"),
                        reply_markup={
                            "inline_keyboard": [[{
                                "text": "↩️ Desmarcar falso positivo",
                                "callback_data": f"unfalsepos:{revision_id}"
                            }]]
                        }
                    )
                    answer_callback_query(
                        callback_id,
                        "Falso positivo recuperado e encaminhado para verificação."
                    )
                    return

                answer_callback_query(
                    callback_id,
                    "Este alerta já está marcado como falso positivo."
                )
                return

            try:
                terminal_text = message_with_status(
                    record,
                    current_status,
                    reverter=record.get("reverted_by") if current_status == "reverted" else None
                )
                synced = edit_telegram_message(
                    record.get("message_id"),
                    terminal_text,
                    parse_mode="HTML",
                    reply_markup=tracked_edit_reply_markup(
                        revision_id,
                        record.get("alert_kind", "normal"),
                        include_resolution_buttons=False
                    )
                )
            except Exception as exc:
                synced = False
                safe_log(f"Falha ao sincronizar alerta terminal {revision_id}: {exc}")
            answer_callback_query(
                callback_id,
                "Este alerta já foi resolvido; o post foi sincronizado." if synced
                else "Alerta já resolvido. Não foi possível sincronizar o post."
            )
            return

        marker_name = actor or "administrador do canal"
        callback_from = callback.get("from") or {}
        reporter_user_id = callback_from.get("id")
        reporter_username = callback_from.get("username")

        with posted_edits_lock:
            live = posted_edits.get(str(revision_text))
            if not live or live.get("status"):
                answer_callback_query(
                    callback_id,
                    "Este alerta já foi resolvido."
                )
                return

            live["status"] = "false_positive"
            live["false_positive_at"] = time.time()
            live["false_positive_by"] = marker_name
            live["reply_markup"] = reply_markup_without_resolution_buttons(
                live.get("reply_markup"),
                revision_id
            )
            record = dict(live)

        try:
            save_posted_edits()
        except Exception as e:
            print(
                "⚠️ Erro ao persistir falso positivo em posted_edits:",
                safe_exception(e)
            )

        fp_item = register_false_positive(
            record, marker_name, reporter_user_id, reporter_username
        )

        # Falso positivo não entra nas estatísticas de desempenho do detector.
        remove_detection_stat(revision_id)

        success = edit_telegram_message(
            record["message_id"],
            false_positive_message(fp_item, fixed=False),
            parse_mode="HTML",
            reply_markup=record.get("reply_markup")
        )

        answer_callback_query(
            callback_id,
            "Falso positivo registrado. Obrigado — o caso entrou na fila de melhoria do detector."
        )

        send_telegram_message(
                (
                    "🏷 <b>Falso positivo encaminhado para verificação.</b>\n"
                    f"🆔 <a href=\"https://pt.wikipedia.org/w/index.php?diff={revision_id}\">{revision_id}</a>\n"
                    f"👤 Marcado por: {html.escape(actor)}"
                ),
                chat_id=TELEGRAM_CHANNEL,
                parse_mode="HTML",
                reply_to_message_id=record.get("message_id"),
                reply_markup={
                    "inline_keyboard": [[
                        {
                            "text": "↩️ Desmarcar falso positivo",
                            "callback_data": f"unfalsepos:{revision_id}"
                        }
                    ]]
                }
            )

        print(
            "🏷 Falso positivo registrado:",
            revision_id,
            "| por:",
            marker_name,
            "| mensagem atualizada:",
            bool(success)
        )
        return

    if action == "resolve":
        revision_id = int(record.get("revision_id") or revision_text)

        if record.get("status"):
            answer_callback_query(callback_id, "Este alerta já foi resolvido.")
            return

        resolved_at = time.time()
        resolver_name = actor or "administrador do canal"

        with posted_edits_lock:
            live = posted_edits.get(str(revision_text))
            if not live or live.get("status"):
                answer_callback_query(callback_id, "Este alerta já foi resolvido.")
                return

            live["status"] = "resolved_no_action"
            live["resolved_at"] = resolved_at
            live["resolved_by"] = resolver_name
            live["reply_markup"] = reply_markup_without_resolution_buttons(
                live.get("reply_markup"),
                revision_id
            )
            record = dict(live)

        try:
            save_posted_edits()
        except Exception as e:
            print(
                "⚠️ Erro ao persistir resolução manual:",
                safe_exception(e)
            )

        success = edit_telegram_message(
            record["message_id"],
            message_with_status(record, "resolved_no_action"),
            parse_mode="HTML",
            reply_markup=record.get("reply_markup")
        )

        mark_detection_stat_resolved_no_action(
            revision_id,
            resolved_at
        )

        record_community_event(
            "resolved_no_action",
            actor=resolver_name,
            title=record.get("title"),
            timestamp=resolved_at,
            revision_id=revision_id,
            latency=max(
                0,
                resolved_at - float(record.get("posted_at", resolved_at))
            ),
            metadata={
                "telegram_message_updated": bool(success),
                "resolution": "seen_no_action_required",
            },
        )

        answer_callback_query(
            callback_id,
            "Pendência resolvida: nenhuma ação necessária."
        )
        print(
            "✅ Alerta resolvido manualmente sem ação necessária:",
            revision_id,
            "| por:",
            resolver_name
        )
        return

    if action == "observe":
        if not username:
            answer_callback_query(callback_id, "Não encontrei a conta deste alerta.")
            return
        if not observe_user(username):
            answer_callback_query(callback_id, "Não foi possível salvar a observação.")
            return
        answer_callback_query(callback_id, f"{username} em observação por 6 horas.")
        actor_line = f"\n👮 Colocada em observação por {actor_html}" if actor_html else ""
        send_telegram_message(
            "🔎 Conta colocada em observação\n\n"
            f'<a href="{html.escape(user_contributions_url(username), quote=True)}">👤 {html.escape(username)}</a>\n'
            "⏳ Duração: 6 horas"
            f"{actor_line}",
            chat_id=TELEGRAM_CHANNEL,
            parse_mode="HTML",
            reply_markup=reversible_action_markup(
                "unobserve",
                username,
                "⛔ Desobservar",
            ),
        )
        return

    if action == "watch":
        if not title:
            answer_callback_query(callback_id, "Não encontrei a página deste alerta.")
            return
        if not add_temporary_watched_page(title):
            answer_callback_query(callback_id, "Não foi possível salvar a vigilância.")
            return
        answer_callback_query(callback_id, f"{title} vigiada por 6 horas.")
        actor_line = f"\n👮 Colocada em vigilância por {actor_html}" if actor_html else ""
        send_telegram_message(
            "👁 Página colocada em vigilância\n\n"
            f"📝 {telegram_page_link_html(title)}\n"
            "⏳ Duração: 6 horas"
            f"{actor_line}",
            chat_id=TELEGRAM_CHANNEL,
            parse_mode="HTML",
            reply_markup=reversible_action_markup(
                "unwatch",
                title,
                "🙈 Desvigiar",
            ),
        )
        return

    if action == "unobserve":
        if not username:
            answer_callback_query(callback_id, "Não encontrei a conta deste alerta.")
            return
        success, removed = stop_observing_user(username)
        if not success:
            answer_callback_query(callback_id, "Não foi possível encerrar a observação.")
            return
        if not removed:
            answer_callback_query(callback_id, f"{username} já não estava em observação.")
            return
        answer_callback_query(callback_id, f"Observação de {username} encerrada.")
        actor_line = f"\n👮 Desobservada por {actor_html}" if actor_html else ""
        send_telegram_message(
            "⛔ Observação encerrada\n\n"
            f'<a href="{html.escape(user_contributions_url(username), quote=True)}">👤 {html.escape(username)}</a>'
            f"{actor_line}",
            chat_id=TELEGRAM_CHANNEL,
            parse_mode="HTML",
            reply_markup=reversible_action_markup(
                "observe",
                username,
                "🔎 Observar novamente (6h)",
            ),
        )
        return

    if action == "unwatch":
        if not title:
            answer_callback_query(callback_id, "Não encontrei a página deste alerta.")
            return
        success, removed = remove_any_watched_page(title)
        if not success:
            answer_callback_query(callback_id, "Não foi possível encerrar a vigilância.")
            return
        if not removed:
            answer_callback_query(callback_id, f"{title} já não estava sendo vigiada.")
            return
        answer_callback_query(callback_id, f"Vigilância de {title} encerrada.")
        actor_line = f"\n👮 Retirada da vigilância por {actor_html}" if actor_html else ""
        send_telegram_message(
            "🙈 Vigilância encerrada\n\n"
            f"📝 {html.escape(title)}"
            f"{actor_line}",
            chat_id=TELEGRAM_CHANNEL,
            parse_mode="HTML",
            reply_markup=reversible_action_markup(
                "watch_perm",
                title,
                "👁 Vigiar novamente",
            ),
        )


# =========================================================
# LISTENER TELEGRAM
# =========================================================

_account_command_slots = threading.BoundedSemaphore(3)


def _process_account_command_async(message, pending=None):
    try:
        process_telegram_command(message, from_channel=False)
    except Exception as exc:
        print("⚠️ Erro inesperado em /conta:", safe_exception(exc), pending)
        send_telegram_message(
            "⚠️ Falha temporária ao consultar a conta.",
            chat_id=(message.get("chat") or {}).get("id"),
        )
    else:
        if pending:
            try:
                _finish_update(pending)
            except OSError as exc:
                safe_log(f"Verificar conclusão de /conta em {pending}: {safe_exception(exc)}")
    finally:
        _account_command_slots.release()


def _dispatch_update(update, pending):
    """Retorna True se a thread de /conta assumiu o registro pendente."""
    callback = update.get("callback_query")
    if callback:
        process_edit_action_callback(callback)
        return False

    message = update.get("message")
    if message:
        text = (message.get("text") or "").strip()
        if text and text.split(maxsplit=1)[0].split("@")[0].lower() == "/conta":
            if not _account_command_slots.acquire(blocking=False):
                send_telegram_message(
                    "⏳ Consultas de conta ocupadas. Aguarde e tente novamente.",
                    chat_id=(message.get("chat") or {}).get("id"),
                )
                return False
            try:
                threading.Thread(
                    target=_process_account_command_async,
                    args=(message, pending), daemon=True, name="telegram-conta",
                ).start()
            except Exception:
                _account_command_slots.release()
                raise
            return True
        process_telegram_command(message, from_channel=False)

    post = update.get("channel_post")
    if post and is_target_channel(post.get("chat", {})):
        process_telegram_command(post, from_channel=True)
    return False


def _telegram_journal():
    bot_id = TELEGRAM_TOKEN.split(":", 1)[0]
    directory = data_path("telegram-" + hashlib.sha256(bot_id.encode()).hexdigest()[:16])
    os.makedirs(directory, mode=0o700, exist_ok=True)
    _sync_directory(DATA_DIR)
    return directory


def _finish_update(pending):
    _replace_json(os.path.splitext(pending)[0] + ".done", {})
    os.unlink(pending)


def _handle_update(update, directory):
    uid = int(update["update_id"])
    pending = os.path.join(directory, f"{uid}.pending")
    done = os.path.join(directory, f"{uid}.done")
    if os.path.exists(done):
        return
    if os.path.exists(pending):
        _sync_directory(directory)
        _read_state(pending, {})
        safe_log(f"Atualização {uid} já registrada. Verificar {pending} antes de repetir.")
        return
    # Não confirmar no polling se a gravação falhar. Não repetir efeitos
    # externos incertos após queda ou erro no meio de uma ação administrativa.
    staged = os.path.join(directory, f"{uid}.staged")
    _replace_json(staged, update)
    os.replace(staged, pending)
    _sync_directory(directory)
    try:
        if not _dispatch_update(update, pending):
            _finish_update(pending)
    except Exception as exc:
        safe_log(f"Atualização {uid} pendente para revisão em {pending}: {safe_exception(exc)}")


def telegram_command_listener():
    offset = None
    directory = _telegram_journal()
    for entry in os.listdir(directory):
        if entry.endswith(".pending"):
            safe_log(f"Revisar atualização interrompida: {directory}/{entry}")

    print("✅ Listener Telegram iniciado.")

    while True:
        try:
            params = {
                "timeout": 30,
                "allowed_updates": json.dumps(
                    [
                        "message",
                        "channel_post",
                        "callback_query"
                    ]
                ),
            }

            if offset is not None:
                params["offset"] = offset

            response = requests.get(
                f"{TELEGRAM_API}/getUpdates",
                params=params,
                timeout=40
            )

            if response.status_code == 409:
                print("❌ TELEGRAM 409 CONFLICT")
                print(
                    "Resposta Telegram:",
                    safe_log_text(response.text)
                )
                time.sleep(30)
                continue

            response.raise_for_status()
            data = response.json()

            if not data.get("ok"):
                raise RuntimeError("Telegram não confirmou getUpdates")
            if offset is not None:
                for entry in os.listdir(directory):
                    if entry.endswith(".done") and entry[:-5].isdigit() and int(entry[:-5]) < offset:
                        os.unlink(os.path.join(directory, entry))
            for update in data.get("result", []):
                _handle_update(update, directory)
                offset = int(update["update_id"]) + 1

        except Exception as e:
            print(
                "⚠️ Erro listener Telegram:",
                safe_exception(e)
            )
            time.sleep(5)


# =========================================================
# EVENTSTREAMS WATCHDOG
# =========================================================

def eventstream_watchdog():
    global stream_connected
    global current_stream_response

    print("✅ Watchdog EventStreams iniciado.")

    while True:
        time.sleep(15)
        cleanup_expired_observations()
        cleanup_expired_ignored_users()

        response_to_close = None

        with stream_lock:
            if (
                stream_connected
                and
                last_stream_event_at is not None
            ):
                elapsed = (
                    time.time()
                    -
                    last_stream_event_at
                )

                if elapsed > STREAM_STALL_SECONDS:
                    print(
                        "⚠️ EventStreams parado por",
                        int(elapsed),
                        "segundos."
                    )

                    response_to_close = (
                        current_stream_response
                    )

                    current_stream_response = None
                    stream_connected = False

        if response_to_close:
            record_status_operation("stream_down", "Fluxo sem eventos recentes")
            try:
                response_to_close.close()
            except Exception:
                pass


# =========================================================
# WIKIMEDIA EVENTSTREAMS
# =========================================================

def is_help_tests_page(title):
    """Ignora Ajuda:Página de testes e todos os títulos com esse início."""
    if not isinstance(title, str):
        return False
    normalized = unicodedata.normalize("NFKD", title.replace("_", " ").strip())
    normalized = "".join(c for c in normalized if not unicodedata.combining(c)).casefold()
    return normalized.startswith("ajuda:pagina de testes")


def is_user_tests_page(title):
    """Ignora subpáginas /Testes no namespace de usuário."""
    if not isinstance(title, str):
        return False

    normalized = title.strip()
    if not re.match(
        r"^(?:Usuário|Usuária|Usuário\s*\(a\)|Usuario|Usuaria|Usuario\s*\(a\)|User)\s*:",
        normalized,
        flags=re.IGNORECASE,
    ):
        return False

    return re.search(
        r"/Testes(?:/|$)",
        normalized,
        flags=re.IGNORECASE,
    ) is not None


def handle_ptwiki_stream_change(change):
    global last_ptwiki_edit_at

    # Logs: bloqueios e eliminações de páginas.
    if change.get("type") == "log":
        log_type = change.get("log_type")
        action = change.get("log_action")

        if log_type == "block":
            if action in (
                "block",
                "reblock"
            ):
                handle_block_event(change)
            elif action == "unblock":
                handle_unblock_for_observation(change)

        elif log_type == "protect":
            # Registra somente proteção e alteração de uma
            # proteção existente. Desproteções são ignoradas.
            if action in ("protect", "modify"):
                handle_protection_event(change)

        elif log_type == "delete" and action in {"delete", "revision"}:
            page_deletion_queue.put(change)
            if action == "delete":
                print(
                    "🗑️ Evento de eliminação de página:",
                    change.get("title"),
                    "| por:",
                    change.get("user")
                )

        return

    # Edições e criação de páginas
    if change.get("type") not in ("edit", "new"):
        return

    if change.get("bot", False):
        return

    # Páginas pessoais de testes não entram no pipeline de
    # análise/alertas. Aceita as formas localizadas do
    # namespace de usuário e qualquer subpágina de /Testes.
    if is_help_tests_page(change.get("title", "")):
        print("🧪 Página de testes de ajuda ignorada:", change.get("title"))
        return

    if is_user_tests_page(change.get("title", "")):
        print(
            "🧪 Página de testes de usuário ignorada:",
            change.get("title"),
        )
        return

    with stream_lock:
        last_ptwiki_edit_at = (
            time.time()
        )

    # Captura a janela na entrada do EventStream, antes da fila
    # de análise, para que exatamente as próximas cinco revisões
    # fiquem marcadas mesmo se o processamento atrasar.
    consume_abuse_filter_test_edit(change)

    if (COPYVIO_BRAVE_KEY and COPYVIO_MODE in {"shadow", "publish"}
            and change.get("namespace") == 0
            and (change.get("revision") or {}).get("new")
            and (change.get("type") == "new" or (change.get("revision") or {}).get("old"))
            and ((change.get("length") or {}).get("new") or 0) > 3000):
        try:
            COPYVIO_QUEUE.put_nowait(change)
        except queue.Full:
            print("⚠️ Fila de suspeitas de cópia cheia; revisão ignorada.")
    analysis_queue.put(change)


def wikimedia_loop():
    global stream_connected
    global last_stream_event_at
    global current_stream_response

    last_event_id = None
    # Os cursores por timestamp podem repetir eventos na fronteira da retomada.
    # Guardamos apenas identificadores da ptwiki e descartamos os mais antigos.
    seen_changes = {}
    failed_change = None
    failed_attempts = 0

    while True:
        response = None
        received_event = False
        disconnect_reason = "Fluxo encerrado pelo servidor"

        try:
            headers = HEADERS.copy()
            if last_event_id:
                headers["Last-Event-ID"] = last_event_id
            print("📡 Conectando ao Wikimedia EventStreams...",
                  "(retomando do último evento)" if last_event_id else "")

            response = requests.get(
                WIKIMEDIA_STREAM,
                headers=headers,
                stream=True,
                timeout=(15, 90),
            )
            response.raise_for_status()

            with stream_lock:
                current_stream_response = response
                stream_connected = True
                last_stream_event_at = time.time()

            for event in SSEClient(response).events():
                if event.event == "error":
                    disconnect_reason = "EventStreams retornou um evento de erro"
                    break
                if not event.data:
                    continue

                try:
                    change = json.loads(event.data)
                except json.JSONDecodeError:
                    continue
                if not isinstance(change, dict):
                    continue

                with stream_lock:
                    last_stream_event_at = time.time()

                if not received_event:
                    record_status_operation("stream_up")
                    received_event = True
                    print("✅ EventStreams recebendo eventos.")

                if change.get("wiki") == "ptwiki":
                    revision = (change.get("revision") or {}).get("new")
                    key = ("revision", revision) if revision else ("rcid", change.get("id"))
                    if key[1] is None or key not in seen_changes:
                        try:
                            handle_ptwiki_stream_change(change)
                        except Exception as exc:
                            record_status_operation("analysis_error", "Falha ao encaminhar evento da ptwiki")
                            print("❌ Erro ao encaminhar evento da ptwiki:", key, safe_exception(exc))
                            failed_key = key if key[1] is not None else event.id
                            failed_attempts = failed_attempts + 1 if failed_key == failed_change else 1
                            failed_change = failed_key
                            if last_event_id and failed_attempts < 3:
                                disconnect_reason = "Retomada após falha no encaminhamento de evento"
                                break
                            print("⚠️ Evento da ptwiki descartado após falha de encaminhamento:", key)
                        else:
                            if key == failed_change or event.id == failed_change:
                                failed_change = None
                                failed_attempts = 0
                            if key[1] is not None:
                                seen_changes[key] = None
                                if len(seen_changes) > STREAM_DEDUP_LIMIT:
                                    del seen_changes[next(iter(seen_changes))]

                # Confirma o cursor depois do encaminhamento ou descarte do evento.
                if event.id:
                    last_event_id = event.id

        except requests.HTTPError as exc:
            code = exc.response.status_code if exc.response is not None else "desconhecido"
            disconnect_reason = f"EventStreams retornou HTTP {code}"
            print("⚠️ EventStreams:", safe_exception(exc))
        except (requests.Timeout, requests.ConnectionError) as exc:
            read_timeout = any(isinstance(arg, urllib3.exceptions.ReadTimeoutError) for arg in exc.args)
            if isinstance(exc, requests.Timeout) or read_timeout:
                disconnect_reason = "Tempo limite da conexão ou leitura do EventStreams"
            else:
                disconnect_reason = "Falha de conexão com EventStreams"
            print("⚠️ EventStreams:", safe_exception(exc))
        except Exception as exc:
            disconnect_reason = "Erro durante a leitura do EventStreams"
            print("⚠️ EventStreams:", safe_exception(exc))
        finally:
            with stream_lock:
                if current_stream_response is response:
                    current_stream_response = None
                stream_connected = False

            if response is not None:
                try:
                    response.close()
                except Exception:
                    pass

        record_status_operation("stream_down", disconnect_reason)
        print(f"🔄 {disconnect_reason}. Reconectando em 5 segundos...")
        time.sleep(5)


# =========================================================
# MAIN
# =========================================================


# =========================================================
# PTWIKI: LISTA DE ALTO RISCO COM ATRASO E REVALIDAÇÃO
# =========================================================
import calendar

# Modos: shadow avalia e persiste decisões sem escrever; publish habilita a
# fila controlada da ptwiki. Qualquer valor inválido volta para shadow.
PTWIKI_HIGH_RISK_MODE = os.environ.get("PTWIKI_HIGH_RISK_MODE", "shadow").strip().lower()
if PTWIKI_HIGH_RISK_MODE not in {"off", "shadow", "publish"}:
    PTWIKI_HIGH_RISK_MODE = "shadow"
WIKI_HIGH_RISK_THRESHOLD = 0.80
WIKI_HIGH_RISK_DELAY_SECONDS = 2 * 60 * 60
WIKI_HIGH_RISK_WRITE_INTERVAL_SECONDS = 21
WIKI_HIGH_RISK_RETRY_SECONDS = 15 * 60
WIKI_HIGH_RISK_DECISION_RETENTION_SECONDS = 30 * 24 * 60 * 60
HIGH_RISK_MANUAL_REVIEW_INTERVAL_SECONDS = 60
HIGH_RISK_MANUAL_CLEANUP_SECONDS = 7 * 24 * 60 * 60
HIGH_RISK_MANUAL_CLEANUP_FILE = data_path("ptwiki_high_risk_manual_cleanup.json")
HIGH_RISK_MANUAL_AUTHORIZED_GROUPS = frozenset((
    "autoreviewer", "rollbacker", "eliminator", "bureaucrat", "sysop", "interface-admin",
))

# Revisão manual 3.0: OAuth autentica a identidade; a conta do bot faz as escritas.
OAUTH_CLIENT_ID = os.environ.get("WIKIMEDIA_OAUTH_CLIENT_ID", "").strip()
OAUTH_CLIENT_SECRET = os.environ.get("WIKIMEDIA_OAUTH_CLIENT_SECRET", "").strip()
OAUTH_REDIRECT_URI = os.environ.get("WIKIMEDIA_OAUTH_REDIRECT_URI", "").strip()
OAUTH_AUTHORIZE_URL = "https://meta.wikimedia.org/w/rest.php/oauth2/authorize"
OAUTH_TOKEN_URL = "https://meta.wikimedia.org/w/rest.php/oauth2/access_token"
OAUTH_PROFILE_URL = "https://meta.wikimedia.org/w/rest.php/oauth2/resource/profile"
MANUAL_REVIEW_PUBLIC_BASE = os.environ.get(
    "MANUAL_REVIEW_PUBLIC_BASE", ""
).rstrip("/")
MANUAL_REVIEW_STATE_FILE = data_path("ptwiki_oauth_review_states.json")
MANUAL_REVIEW_STATE_TTL = 10 * 60
MANUAL_REVIEW_HTTP_PORT = int(os.environ.get("PORT", "8080"))
MANUAL_REVIEW_ALLOWED_RETURN_HOSTS = frozenset(("pt.wikipedia.org",))
manual_review_state_lock = threading.Lock()
WIKI_HIGH_RISK_RESOLVED_TTL_SECONDS = 30 * 60
HIGH_RISK_ARCHIVE_FILE = data_path("ptwiki_high_risk_archive.json")
HIGH_RISK_CANDIDATES_FILE = data_path("ptwiki_high_risk_candidates_v1.json")
HIGH_RISK_WRITE_CONTROL_FILE = data_path("ptwiki_high_risk_write_control.json")
HIGH_RISK_WRITE_LOCK = threading.RLock()
HIGH_RISK_SUMMARY_STATE_FILE = data_path("ptwiki_high_risk_summary_state.json")
HIGH_RISK_SUMMARY_STATE_LOCK = threading.Lock()
high_risk_archive = {}
high_risk_archive_lock = threading.RLock()
high_risk_candidates_lock = threading.RLock()


def high_risk_publish_enabled():
    return PTWIKI_HIGH_RISK_MODE == "publish"



def wiki_safe_text(value):
    """Escapa caracteres que poderiam alterar o wikitext da lista."""
    return (
        str(value or "—")
        .replace("&", "&amp;")
        .replace("'", "&#39;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace("[", "&#91;")
        .replace("]", "&#93;")
        .replace("|", "&#124;")
    )


def format_high_risk_utc(record):
    value = record.get("revision_timestamp")
    try:
        if isinstance(value, (int, float)):
            moment = datetime.fromtimestamp(float(value), timezone.utc)
        elif value:
            moment = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
            moment = moment.astimezone(timezone.utc)
        else:
            moment = datetime.fromtimestamp(
                float(record.get("posted_at") or 0), timezone.utc
            )
    except (TypeError, ValueError, OverflowError):
        return "data desconhecida"
    return moment.strftime("%Y-%m-%d %H:%M:%S UTC")


def high_risk_record_date(record):
    value = record.get("revision_timestamp")
    try:
        if isinstance(value, (int, float)):
            moment = datetime.fromtimestamp(float(value), timezone.utc)
        elif value:
            moment = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
            moment = moment.astimezone(timezone.utc)
        else:
            moment = datetime.fromtimestamp(float(record.get("posted_at") or 0), timezone.utc)
    except (TypeError, ValueError, OverflowError):
        moment = datetime.now(timezone.utc)
    return moment.strftime("%Y-%m-%d")


def high_risk_account_link(username):
    username = str(username or "Desconhecido")
    encoded = quote(username.replace(" ", "_"), safe="")
    return (
        f"[https://pt.wikipedia.org/wiki/Usu%C3%A1rio:{encoded} "
        f"{wiki_safe_text(username)}]"
    )


def high_risk_action(record):
    status = record.get("status")
    if status == "reverted":
        return "Revertido", record.get("reverted_by"), record.get("reverted_at")
    if status == "self_reverted":
        return (
            "Autorrevertido",
            record.get("reverted_by") or record.get("username"),
            record.get("reverted_at"),
        )
    if status == "patrolled":
        return "Patrulhado", record.get("patrolled_by"), record.get("patrolled_at")
    if status == "deleted":
        return "Eliminado", record.get("deleted_by"), record.get("deleted_at")
    if status == "resolved_no_action":
        return "Resolvido sem ação necessária", None, record.get("resolved_at")
    if status == "false_positive":
        return "Marcado como falso positivo", None, record.get("false_positive_at")
    if status == "manual_vandalism":
        return "Resolvido manualmente: edição indevida", record.get("manual_reviewer"), record.get("manual_reviewed_at")
    if status == "manual_clean":
        return "Resolvido manualmente: edição legítima", record.get("manual_reviewer"), record.get("manual_reviewed_at")
    return None, None, None


def wiki_preview_spam_safe_text(value):
    """Neutraliza URLs/domínios somente na prévia publicada pelo bot, sem alterar o diff original."""
    text = str(value or "")
    # Quebra esquemas e separadores típicos de host para impedir autolink/spamblacklist.
    text = re.sub(r"(?i)\bhttps?://", lambda m: "https&#58;//" if m.group(0).lower().startswith("https") else "http&#58;//", text)
    text = re.sub(
        r"(?i)\b((?:[a-z0-9-]+\.)+[a-z]{2,})(?=(?:[/:?#\s]|$))",
        lambda m: m.group(1).replace(".", "&#46;"),
        text,
    )
    return text


def high_risk_diff_excerpt(record, limit=360):
    """Prévia lado a lado, destacando somente os trechos alterados."""
    def compact(value): return re.sub(r"\s+", " ", str(value or "")).strip()
    def highlighted_pair(before_text, after_text):
        token_re = re.compile(r"\s+|[^\W_]+|[^\w\s]", flags=re.UNICODE)
        left_tokens, right_tokens = token_re.findall(before_text), token_re.findall(after_text)
        matcher = difflib.SequenceMatcher(None, left_tokens, right_tokens, autojunk=False); left_parts, right_parts = [], []
        for tag, i1, i2, j1, j2 in matcher.get_opcodes():
            left, right = wiki_safe_text("".join(left_tokens[i1:i2])), wiki_safe_text("".join(right_tokens[j1:j2]))
            if tag == "equal": left_parts.append(left); right_parts.append(right)
            else:
                if left: left_parts.append('<span style="background:#ffe49c; font-weight:bold">' + left + '</span>')
                if right: right_parts.append('<span style="background:#a7d8ff; font-weight:bold">' + right + '</span>')
        return "".join(left_parts), "".join(right_parts)
    old, new = compact(record.get("diff_removed")), compact(record.get("diff_added"))
    if not old and not new: return ""
    old, new = wiki_preview_spam_safe_text(old), wiki_preview_spam_safe_text(new)
    matcher = difflib.SequenceMatcher(None, old, new, autojunk=False); changes = [op for op in matcher.get_opcodes() if op[0] != "equal"]
    if changes:
        _, i1, i2, j1, j2 = max(changes, key=lambda op: max(op[2]-op[1], op[4]-op[3])); before = old[max(0,i1-65):min(len(old),i2+65)][:limit]; after = new[max(0,j1-65):min(len(new),j2+65)][:limit]
    else: before, after = old[:limit//2], new[:limit//2]
    if before and after: old_line, new_line = highlighted_pair(before, after)
    else:
        old_line = wiki_safe_text(before) if before else "(sem texto anterior)"; new_line = wiki_safe_text(after) if after else "(texto removido)"
        if before: old_line = '<span style="background:#ffe49c; font-weight:bold">' + old_line + '</span>'
        if after: new_line = '<span style="background:#a7d8ff; font-weight:bold">' + new_line + '</span>'
    # table-layout:fixed impede que URLs, referências ou sequências sem espaços
    # alarguem a tabela. overflow-wrap/word-break mantêm o conteúdo dentro
    # de cada metade do diferencial, inclusive em telas estreitas.
    cell_common = (
        "width:50%; max-width:0; min-width:0; vertical-align:top; "
        "padding:0.35em; box-sizing:border-box; white-space:normal; "
        "overflow-wrap:anywhere; word-wrap:break-word; word-break:break-word"
    )
    return ('<div style="margin:0.3em 0; padding:0.35em; border:1px solid #a2a9b1; background:#ffffff; max-width:100%; box-sizing:border-box; overflow:hidden"><small>Prévia das alterações (trecho aproximado):</small><br>'
            '<table style="width:100%; max-width:100%; table-layout:fixed; border-collapse:separate; border-spacing:0.35em 0.2em; box-sizing:border-box"><tr><td style="' + cell_common + '; border:1px solid #f0c36d; background:#fffdf5"><small style="white-space:normal; overflow-wrap:anywhere; word-break:break-word">− <b>Antes:</b> ' + old_line + '</small></td>'
            '<td style="' + cell_common + '; border:1px solid #8ec5e8; background:#f7fcff"><small style="white-space:normal; overflow-wrap:anywhere; word-break:break-word">+ <b>Depois:</b> ' + new_line + '</small></td></tr></table></div>')


HIGH_RISK_PATTERN_MIN_PER_CLASS = 3
HIGH_RISK_PATTERN_MAX_SAMPLES_PER_CLASS = None
HIGH_RISK_PATTERN_VERSION = 3
HIGH_RISK_PATTERN_MODEL_FILE = data_path("pattern_model.json")
HIGH_RISK_PATTERN_VALIDATION_FILE = data_path("pattern_validation.json")
HIGH_RISK_PATTERN_CATALOG_FILE = data_path("pattern_catalog.json")
HIGH_RISK_PATTERN_PUBLICATION_STATE_FILE = data_path("pattern_publication_state.json")
HIGH_RISK_PATTERN_PUBLICATION_LOCK_FILE = data_path("pattern_publication.lock")
HIGH_RISK_PATTERN_PUBLICATION_INTERVAL_SECONDS = 24 * 60 * 60
HIGH_RISK_PATTERN_PUBLICATION_LEASE_SECONDS = 30 * 60
HIGH_RISK_PATTERN_PERSIST_LOCK = threading.Lock()
HIGH_RISK_PATTERN_MODEL_CACHE = None
HIGH_RISK_PATTERN_MODEL_CACHE_LOCK = threading.RLock()
HIGH_RISK_PATTERN_CONTEXT_MIN = 20
HIGH_RISK_PATTERN_MIN_MATCH = 0.03
HIGH_RISK_PATTERN_MIN_MARGIN = 0.01

HIGH_RISK_PATTERN_STOPWORDS = frozenset((
    "a", "as", "o", "os", "um", "uma", "uns", "umas", "de", "da",
    "do", "das", "dos", "em", "no", "na", "nos", "nas", "por", "para",
    "com", "sem", "sob", "sobre", "entre", "que", "quem", "qual", "quais",
    "como", "quando", "onde", "mais", "menos", "muito", "muita", "muitos",
    "muitas", "ser", "estar", "foi", "foram", "era", "sao", "seu", "sua",
    "seus", "suas", "ele", "ela", "eles", "elas", "isso", "isto", "aquele",
    "aquela", "the", "and", "for", "with", "from", "that", "this", "was",
    "were", "are", "but", "not", "you", "your", "have", "has", "had",
))


def high_risk_pattern_label(status):
    """Usa somente as categorias de desfecho definidas para a página."""
    if status in ("reverted", "deleted", "manual_vandalism"):
        return "vandalismo"
    if status in ("patrolled", "false_positive", "manual_clean"):
        return "sem_vandalismo"
    return None


def high_risk_pattern_context(record):
    prefix, separator, _ = str(record.get("title") or "").partition(":")
    if not separator:
        return "artigos"
    prefix = prefix.casefold()
    if prefix == "discussão" or " discussão" in prefix or prefix.startswith("discussão de "):
        return "discussoes"
    if prefix in {"usuário", "usuário(a)", "usuária", "ajuda", "wikipédia", "portal", "categoria", "ficheiro", "arquivo", "predefinição", "mediawiki", "módulo", "livro", "tópico"}:
        return "outros"
    return "artigos"


def high_risk_pattern_features(record):
    """Extrai palavras, pares de palavras e formas simples do diff."""
    added = str(record.get("diff_added") or "")[:MAX_DIFF_CHARS]
    removed = str(record.get("diff_removed") or "")[:MAX_DIFF_CHARS]
    features = set()
    # Remove signatures and reference markup from lexical features, retaining structural signals.
    def lexical_text(text):
        text = re.sub(r"\[\[(?:usuário(?:\(a\))?(?: discussão)?|user(?: talk)?|especial:contribuições):[^\]]*\]\]", " ", text, flags=re.I)
        text = re.sub(r"\b\d{1,2}:\d{2}[^\n]{0,70}\(UTC\)", " ", text, flags=re.I)
        text = re.sub(r"<ref\b[^>]*>.*?</ref\s*>|<ref\b[^>]*/>|https?://[^\s<>]+", " ", text, flags=re.I|re.S)
        return re.sub(r"\b(?:citar|cite|url|https|www|acessodata|ref)\b", " ", text, flags=re.I)

    def normalized_words(text):
        normalized = unicodedata.normalize("NFKC", text).casefold()
        words = re.findall(r"[^\W_]{3,}", normalized, flags=re.UNICODE)
        result = []
        for word in words:
            folded = unicodedata.normalize("NFKD", word)
            word = "".join(ch for ch in folded if not unicodedata.combining(ch))
            if len(word) >= 3 and not word.isdigit() and word not in HIGH_RISK_PATTERN_STOPWORDS:
                result.append(word)
        return result[:180]

    for side, text in (("add", added), ("remove", removed)):
        words = normalized_words(lexical_text(text))
        for word in set(words):
            features.add(f"{side}:word:{word}")
        for first, second in zip(words, words[1:]):
            if first != second:
                features.add(f"{side}:pair:{first}_{second}")

        char_count = len(text.strip())
        if char_count:
            size = "short" if char_count < 80 else "medium" if char_count < 500 else "long"
            features.add(f"{side}:size:{size}")
            if re.search(r"https?://|www\.", text, flags=re.IGNORECASE):
                features.add(f"{side}:has_url")
            if re.search(r"<ref\b|\{\{\s*(?:citar|cite)", text, flags=re.IGNORECASE):
                features.add(f"{side}:has_reference")
            if re.search(r"\[\[Categoria:", text, flags=re.IGNORECASE):
                features.add(f"{side}:has_category")

    if len(removed.strip()) > max(300, len(added.strip()) * 3):
        features.add("shape:large_removal")
    if not added.strip() and removed.strip():
        features.add("shape:blanking")
    if added.count("!") >= 4:
        features.add("shape:many_exclamation_marks")
    if re.search(r"(.)\1{5,}", added, flags=re.DOTALL):
        features.add("shape:repeated_character_run")
    for pattern, code in ((r"\b(?:18|19|20)\d{2}\b", "year"), (r"\b\d+(?:[.,]\d+)?\b", "number"), (r"\b(?:não|nunca|jamais|nem)\b", "negation")):
        before = Counter(re.findall(pattern, lexical_text(removed), flags=re.I))
        after = Counter(re.findall(pattern, lexical_text(added), flags=re.I))
        if before != after and before and after:
            features.add("shape:changed_" + code)
        elif code == "negation" and before != after:
            features.add("shape:changed_negation")
    return features


def build_high_risk_pattern_model(records):
    """Constrói modelo em memória sem persistir dados."""

    def build(rows):
        samples = {"vandalismo": [], "sem_vandalismo": []}
        ids = {key: [] for key in samples}
        for record in rows:
            label = high_risk_pattern_label(record.get("status"))
            if not label:
                continue
            features = high_risk_pattern_features(record)
            if features:
                samples[label].append(features)
                ids[label].append(str(record.get("revision_id") or ""))
        df = Counter()
        for items in samples.values():
            for features in items:
                df.update(features)
        total = sum(map(len, samples.values()))
        return {"samples": samples, "ids": ids, "counts": {k: len(v) for k,v in samples.items()},
                "idf": {k: math.log((total+1)/(v+1))+1 for k,v in df.items()},
                "ready": all(len(v) >= HIGH_RISK_PATTERN_MIN_PER_CLASS for v in samples.values())}
    model = build(records)
    model["contexts"] = {group: build([r for r in records if high_risk_pattern_context(r)==group]) for group in ("artigos", "discussoes", "outros")}
    return model

def train_high_risk_pattern_model():
    global HIGH_RISK_PATTERN_MODEL_CACHE
    with HIGH_RISK_PATTERN_MODEL_CACHE_LOCK:
        with high_risk_archive_lock:
            records = [dict(item) for item in high_risk_archive.values()]
        model = build_high_risk_pattern_model(records)
        try:
            persist_high_risk_pattern_model(model)
        except Exception as exc:
            print("Falha ao persistir padrões:", safe_exception(exc))
        HIGH_RISK_PATTERN_MODEL_CACHE = model
        return model


def cached_high_risk_pattern_model():
    """Return the last trained model; train only when the cache is empty."""
    with HIGH_RISK_PATTERN_MODEL_CACHE_LOCK:
        if HIGH_RISK_PATTERN_MODEL_CACHE is not None:
            return HIGH_RISK_PATTERN_MODEL_CACHE
        return train_high_risk_pattern_model()


def persist_high_risk_pattern_model(model):
    """Snapshots derivados; o arquivo histórico permanece a fonte de verdade."""
    def serializable(group):
        return {**group, "samples": {k: [sorted(x) for x in v] for k, v in group["samples"].items()}}

    def catalog(group):
        counts = group["counts"]
        frequencies = {k: Counter(f for sample in v for f in sample) for k, v in group["samples"].items()}
        a, b = "vandalismo", "sem_vandalismo"
        rows = []
        for feature in sorted(set(frequencies[a]) | set(frequencies[b])):
            n, m = frequencies[a][feature], frequencies[b][feature]
            if n + m < 3:
                continue
            pa = n / counts[a] if counts[a] else None
            pb = m / counts[b] if counts[b] else None
            rows.append({"feature": feature, "counts": {a: n, b: m}, "frequency": {a: pa, b: pb},
                         "difference": pa - pb if pa is not None and pb is not None else None})
        rows.sort(key=lambda r: abs(r["difference"] or 0), reverse=True)
        return {"counts": counts, "patterns": rows}

    groups = {"geral": {k: v for k, v in model.items() if k != "contexts"}, **model.get("contexts", {})}
    stamp = datetime.now(timezone.utc).isoformat()
    metadata = {"version": HIGH_RISK_PATTERN_VERSION, "generated_at": stamp}
    with HIGH_RISK_PATTERN_PERSIST_LOCK:
        atomic_write_json(HIGH_RISK_PATTERN_MODEL_FILE, {**metadata, "groups": {k: serializable(v) for k, v in groups.items()}})
        atomic_write_json(HIGH_RISK_PATTERN_CATALOG_FILE, {**metadata, "groups": {k: catalog(v) for k, v in groups.items()}})


def pattern_public_summary(catalog, limit=5):
    labels = {"shape:large_removal": "Remoção extensa", "shape:blanking": "Remoção sem acréscimo", "shape:many_exclamation_marks": "Múltiplas exclamações", "shape:repeated_character_run": "Caracteres repetidos", "shape:changed_year": "Alteração de ano", "shape:changed_number": "Alteração numérica", "shape:changed_negation": "Alteração de negação"}
    for side, name in (("add", "Acréscimo"), ("remove", "Remoção")):
        for key, desc in (("has_url", "URL"), ("has_reference", "referência"), ("has_category", "categoria"), ("size:short", "trecho curto"), ("size:medium", "trecho médio"), ("size:long", "trecho longo")):
            labels[side + ":" + key] = name + ": " + desc
    rows = [r for r in catalog.get("patterns", []) if r.get("feature") in labels and r.get("difference") is not None]
    result = []
    for positive in (True, False):
        selected = sorted((r for r in rows if (r["difference"] > 0 if positive else r["difference"] < 0)), key=lambda r: abs(r["difference"]), reverse=True)[:limit]
        result.append(("Mais frequentes nas indevidas" if positive else "Mais frequentes nas legítimas", [f"{labels[r['feature']]} — indevidas {r['counts']['vandalismo']} ({r['frequency']['vandalismo']:.1%}); legítimas {r['counts']['sem_vandalismo']} ({r['frequency']['sem_vandalismo']:.1%})" for r in selected]))
    return result


def pattern_catalog_snapshot():
    data = load_json(HIGH_RISK_PATTERN_CATALOG_FILE, {})
    if not isinstance(data, dict) or not data.get("groups"):
        raise ValueError("Catálogo ainda indisponível; aguarde a atualização do modelo.")
    return data


def pattern_validation_timestamp(value):
    if isinstance(value, (int, float)):
        return float(value) if math.isfinite(value) else None
    return parse_mw_timestamp(value)


def pattern_validation_metrics(pairs):
    a, b = "vandalismo", "sem_vandalismo"
    tp = sum(y == a and p == a for y,p in pairs)
    tn = sum(y == b and p == b for y,p in pairs)
    fp = sum(y == b and p == a for y,p in pairs)
    fn = sum(y == a and p == b for y,p in pairs)
    ua = sum(y == a and p is None for y,p in pairs)
    ub = sum(y == b and p is None for y,p in pairs)
    def ratio(n,d): return n/d if d else None
    return dict(tp=tp, tn=tn, fp=fp, fn=fn, inconclusive_positive=ua,
                inconclusive_negative=ub, total=len(pairs),
                sensitivity=ratio(tp,tp+fn), specificity=ratio(tn,tn+fp),
                ppv=ratio(tp,tp+fp), npv=ratio(tn,tn+fn),
                f1=ratio(2*tp,2*tp+fp+fn), coverage=ratio(tp+tn+fp+fn,len(pairs)))


def run_pattern_validation():
    with high_risk_archive_lock:
        records = [dict(r) for r in high_risk_archive.values()]
    fields = {"reverted":"reverted_at", "deleted":"deleted_at", "patrolled":"patrolled_at", "false_positive":"false_positive_at", "manual_clean":"manual_reviewed_at", "manual_vandalism":"manual_reviewed_at"}
    rows = []
    for r in records:
        t = pattern_validation_timestamp(r.get("revision_timestamp"))
        known = pattern_validation_timestamp(r.get(fields.get(r.get("status"), "")))
        if t is not None and known is not None and known >= t and high_risk_pattern_label(r.get("status")) and high_risk_pattern_features(r):
            rows.append((t,known,r))
    rows.sort(key=lambda x:x[0])
    result = {"generated_at":datetime.now(timezone.utc).isoformat(), "version":BOT_VERSION, "eligible":len(rows), "excluded_missing_or_ineligible":len(records)-len(rows), "groups":{}}
    if len(rows) >= 10:
        cutoff = rows[int(len(rows)*0.8)][0]
        test = [r for t,k,r in rows if t >= cutoff]
        # Conservative separation: no shared author or page across train/test.
        def key(v): return str(v or "").replace("_"," ").strip().casefold()
        users = {key(r.get("username")) for r in test} - {""}
        titles = {key(r.get("title")) for r in test} - {""}
        prior = [r for t,k,r in rows if t < cutoff and k < cutoff]
        train = [r for r in prior if key(r.get("username")) not in users and key(r.get("title")) not in titles]
        model = build_high_risk_pattern_model(train)
        result.update(cutoff=datetime.fromtimestamp(cutoff,timezone.utc).isoformat(), train=len(train), test=len(test), excluded_overlap=len(prior)-len(train), train_counts=model["counts"], ready=model["ready"])
        if model["ready"]:
            groups = {g:{"pattern":[],"risk":[],"pattern_paired":[],"risk_paired":[]} for g in ("geral","artigos","discussoes","outros")}
            for r in test:
                y = high_risk_pattern_label(r.get("status"))
                p = classify_high_risk_pattern(r,model)["label"]
                try:
                    risk = float(r.get("revert_risk"))
                    q = ("vandalismo" if risk >= .8 else "sem_vandalismo") if 0 <= risk <= 1 else None
                except (TypeError,ValueError): q = None
                for g in ("geral",high_risk_pattern_context(r)):
                    groups[g]["pattern"].append((y,p)); groups[g]["risk"].append((y,q))
                    if p is not None and q is not None:
                        groups[g]["pattern_paired"].append((y,p)); groups[g]["risk_paired"].append((y,q))
            result["groups"] = {g:{k:pattern_validation_metrics(v) for k,v in d.items()} for g,d in groups.items()}
    old = load_json(HIGH_RISK_PATTERN_VALIDATION_FILE,{})
    history = old.get("history",[]) if isinstance(old,dict) else []
    if not isinstance(history,list): history=[]
    atomic_write_json(HIGH_RISK_PATTERN_VALIDATION_FILE,{"latest":result,"history":(history+[result])[-365:]})
    return result


def pattern_validation_summary():
    data = load_json(HIGH_RISK_PATTERN_VALIDATION_FILE,{})
    r = data.get("latest",{}) if isinstance(data,dict) else {}
    if not r: return "Validação ainda indisponível."
    lines = ["Validação temporal retrospectiva (UTC): " + str(r.get("generated_at","")),
             f"Elegíveis: {r.get('eligible',0)}; treino: {r.get('train',0)}; teste: {r.get('test',0)}; excluídos por autor/página compartilhados: {r.get('excluded_overlap',0)}.",
             "Métricas condicionadas às classificações conclusivas; cobertura inclui todos os casos. Revert Risk: limiar fixo de 80%. Amostra selecionada por alertas; rótulos operacionais, não padrão-ouro."]
    if not r.get("ready"): lines.append("Treino insuficiente após separação temporal.")
    def pct(v): return "N/D" if v is None else f"{v:.1%}"
    for g,d in r.get("groups",{}).items():
        lines.append(g.capitalize())
        for k,label in (("pattern","Padrões"),("risk","Revert Risk"),("pattern_paired","Padrões (pareados)"),("risk_paired","Risk (pareados)")):
            m=d[k]
            lines.append(f"{label}: n={m['total']}; VP={m['tp']} VN={m['tn']} FP={m['fp']} FN={m['fn']}; inconclusivos={m['inconclusive_positive']+m['inconclusive_negative']}; sens. {pct(m['sensitivity'])}; esp. {pct(m['specificity'])}; VPP {pct(m['ppv'])}; VPN {pct(m['npv'])}; F1 {pct(m['f1'])}; cobertura {pct(m['coverage'])}.")
    return "\n".join(lines)


def build_pattern_wikitext(data):
    lines = ["__NOTOC__", "Aprendizado experimental de padrões em edições arquivadas. Sem alteração do risco ou dos alertas. Frequências descritivas, não probabilidades de vandalismo. A amostra é selecionada por alertas e não representa todas as edições.", "Atualização (UTC): " + str(data.get("generated_at", "")), "== Validação retrospectiva ==", *["* " + line for line in pattern_validation_summary().splitlines()]]
    for key in ("geral", "artigos", "discussoes", "outros"):
        group = data["groups"].get(key, {})
        counts = group.get("counts", {})
        lines.extend(["== " + key.capitalize() + " ==", f"* Indevidas: {counts.get('vandalismo', 0)}; legítimas: {counts.get('sem_vandalismo', 0)}"])
        for heading, rows in pattern_public_summary(group):
            lines.append("=== " + heading + " ===")
            lines.extend("* " + row for row in rows)
            if not rows:
                lines.append("* Sem dados suficientes.")
    return "\n".join(lines)


def pattern_publication_worker():
    while True:
        try:
            if high_risk_publish_enabled() and not high_risk_writing_paused():
                publication_token = claim_pattern_publication_slot()
                if publication_token:
                    published = False
                    try:
                        train_high_risk_pattern_model()
                        try:
                            run_pattern_validation()
                        except Exception as exc:
                            print("Falha na validação de padrões:", safe_exception(exc))
                        queue_wiki_edit(
                            WIKI_PATTERN_TITLE,
                            build_pattern_wikitext(pattern_catalog_snapshot()),
                            "Atualizando catálogo de padrões de edições",
                        )
                        published = True
                    finally:
                        finish_pattern_publication_slot(publication_token, published)
        except Exception as exc:
            print("⚠️ Falha na publicação de padrões:", safe_exception(exc))
        # Reavalia a agenda; o estado persistente evita nova publicação após
        # reinício do processo e o lease impede duas instâncias simultâneas.
        time.sleep(300)


def claim_pattern_publication_slot(now=None):
    """Claim the daily publication across restarts and concurrent processes."""
    now = float(now if now is not None else time.time())
    lock_directory = os.path.dirname(HIGH_RISK_PATTERN_PUBLICATION_LOCK_FILE) or "."
    os.makedirs(lock_directory, exist_ok=True)
    with open(HIGH_RISK_PATTERN_PUBLICATION_LOCK_FILE, "a+", encoding="utf-8") as lock_file:
        fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
        state = load_json(HIGH_RISK_PATTERN_PUBLICATION_STATE_FILE, {})
        if not isinstance(state, dict):
            state = {}
        try:
            last_success = float(state.get("last_success_at") or 0)
            lease_until = float(state.get("lease_until") or 0)
        except (TypeError, ValueError, OverflowError):
            last_success = lease_until = 0
        if last_success <= 0:
            # Migra a agenda sem provocar nova publicação logo após atualizar
            # o código: o catálogo persistido já registra a última execução.
            catalog = load_json(HIGH_RISK_PATTERN_CATALOG_FILE, {})
            generated_at = catalog.get("generated_at") if isinstance(catalog, dict) else None
            try:
                last_success = datetime.fromisoformat(
                    str(generated_at).replace("Z", "+00:00")
                ).timestamp()
            except (TypeError, ValueError, OverflowError):
                last_success = 0
            if last_success > 0:
                state["last_success_at"] = last_success
                atomic_write_json(HIGH_RISK_PATTERN_PUBLICATION_STATE_FILE, state)
        if now - last_success < HIGH_RISK_PATTERN_PUBLICATION_INTERVAL_SECONDS:
            return None
        if lease_until > now:
            return None
        token = f"{os.getpid()}:{threading.get_ident()}:{now:.6f}"
        state.update({
            "lease_token": token,
            "lease_until": now + HIGH_RISK_PATTERN_PUBLICATION_LEASE_SECONDS,
            "started_at": now,
        })
        atomic_write_json(HIGH_RISK_PATTERN_PUBLICATION_STATE_FILE, state)
        return token


def finish_pattern_publication_slot(token, succeeded, now=None):
    now = float(now if now is not None else time.time())
    lock_directory = os.path.dirname(HIGH_RISK_PATTERN_PUBLICATION_LOCK_FILE) or "."
    os.makedirs(lock_directory, exist_ok=True)
    with open(HIGH_RISK_PATTERN_PUBLICATION_LOCK_FILE, "a+", encoding="utf-8") as lock_file:
        fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
        state = load_json(HIGH_RISK_PATTERN_PUBLICATION_STATE_FILE, {})
        if not isinstance(state, dict) or state.get("lease_token") != token:
            return False
        state.pop("lease_token", None)
        state["lease_until"] = 0
        if succeeded:
            state["last_success_at"] = now
            state.pop("last_error_at", None)
        else:
            state["last_error_at"] = now
        atomic_write_json(HIGH_RISK_PATTERN_PUBLICATION_STATE_FILE, state)
        return True


def process_pattern_command(command, argument, chat_id):
    try:
        if command == "/validacao":
            message = pattern_validation_summary()
            chunk = ""
            for line in message.splitlines():
                if len(chunk)+len(line)>3000:
                    send_telegram_message(chunk, chat_id=chat_id)
                    chunk = ""
                chunk += line + "\n"
            if chunk: send_telegram_message(chunk, chat_id=chat_id)
            return
        if command == "/analisepadrao":
            if not re.fullmatch(r"[1-9][0-9]{0,19}", argument):
                send_telegram_message("Uso: /analisepadrao <revid>", chat_id=chat_id)
                return
            with high_risk_archive_lock:
                record = next((dict(r) for r in high_risk_archive.values() if str(r.get("revision_id")) == argument), None)
            if record is None:
                send_telegram_message("Revisão não encontrada no arquivo de alto risco.", chat_id=chat_id)
                return
            result = classify_high_risk_pattern(record, cached_high_risk_pattern_model())
            label = {"vandalismo": "indevida", "sem_vandalismo": "legítima"}.get(result["label"], "inconclusiva")
            features = high_risk_pattern_features(record)
            structural = sorted(f for f in features if ":word:" not in f and ":pair:" not in f)
            message = f"Revisão {argument} — contexto: {high_risk_pattern_context(record)}\nClassificação experimental: {label}\nSemelhança com indevidas: {result['vandalismo_similarity']:.1%}\nSemelhança com legítimas: {result['sem_vandalismo_similarity']:.1%}\nSinais estruturais: " + (", ".join(structural) or "nenhum") + "\nNão altera o risco; semelhanças não são probabilidades."
        else:
            data = pattern_catalog_snapshot()
            message = "Aprendizado experimental — " + str(data.get("generated_at", ""))
            for key, group in data["groups"].items():
                counts = group.get("counts", {})
                message += f"\n{key}: {counts.get('vandalismo', 0)} indevidas / {counts.get('sem_vandalismo', 0)} legítimas"
            if command == "/padroes":
                for heading, rows in pattern_public_summary(data["groups"].get("geral", {})):
                    message += "\n\n" + heading + "\n" + "\n".join(rows)
            message += "\nConsulte /validacao para o desempenho retrospectivo."
        send_telegram_message(message, chat_id=chat_id)
    except Exception as exc:
        print("⚠️ Consulta de padrões:", safe_exception(exc))
        send_telegram_message("Consulta de padrões temporariamente indisponível.", chat_id=chat_id)


def high_risk_pattern_similarity(left, right, idf):
    union = left | right
    if not union:
        return 0.0
    union_weight = sum(idf.get(feature, 1.0) for feature in union)
    if union_weight <= 0:
        return 0.0
    shared_weight = sum(idf.get(feature, 1.0) for feature in left & right)
    return shared_weight / union_weight


def classify_high_risk_pattern(record, model):
    context = high_risk_pattern_context(record)
    local = model.get("contexts", {}).get(context, {})
    if local and all(n >= HIGH_RISK_PATTERN_CONTEXT_MIN for n in local.get("counts", {}).values()):
        model = local
    features = high_risk_pattern_features(record)
    counts = model.get("counts", {})
    result = {
        "label": None,
        "vandalismo_similarity": 0.0,
        "sem_vandalismo_similarity": 0.0,
        "counts": counts,
        "ready": bool(model.get("ready")),
    }
    if not model.get("ready") or not features:
        return result

    idf = model.get("idf", {})
    for label in ("vandalismo", "sem_vandalismo"):
        similarities = sorted(
            (
                high_risk_pattern_similarity(features, sample, idf)
                for i, sample in enumerate(model.get("samples", {}).get(label, []))
                if not record.get("revision_id") or str(record["revision_id"]) != model.get("ids", {}).get(label, [""] * len(model.get("samples", {}).get(label, [])))[i]
            ),
            reverse=True,
        )
        if similarities:
            # A média dos três exemplos mais próximos limita o peso de um caso único.
            result[label + "_similarity"] = (
                sum(similarities[:3]) / min(3, len(similarities))
            )

    vandalismo = result["vandalismo_similarity"]
    sem_vandalismo = result["sem_vandalismo_similarity"]
    if (
        max(vandalismo, sem_vandalismo) >= HIGH_RISK_PATTERN_MIN_MATCH
        and abs(vandalismo - sem_vandalismo) >= HIGH_RISK_PATTERN_MIN_MARGIN
    ):
        result["label"] = "vandalismo" if vandalismo > sem_vandalismo else "sem_vandalismo"
    return result


def high_risk_pattern_annotation(record, model):
    label = high_risk_pattern_label(record.get("status"))
    if label:
        label_text = "edição indevida" if label == "vandalismo" else "edição legítima"
        return (
            "<small>'''Rótulo registrado para aprendizagem:''' "
            + label_text + "</small>"
        )

    if high_risk_action(record)[0] is not None:
        return ""

    result = classify_high_risk_pattern(record, model)
    if not result["ready"]:
        return ""

    vandalismo = result["vandalismo_similarity"]
    sem_vandalismo = result["sem_vandalismo_similarity"]
    if result["label"] == "vandalismo":
        assessment = "mais próximo de padrões de edições incorretas"
    elif result["label"] == "sem_vandalismo":
        assessment = "mais próximo de padrões de edições válidas"
    else:
        assessment = "sem correspondência clara entre as classes"
    return (
        "<small>'''Padrão IA (sem alterar o risco):''' "
        + assessment
        + f" · semelhança com indevidas {vandalismo:.0%}, com legítimas {sem_vandalismo:.0%}</small>"
    )


def high_risk_background(record):
    if high_risk_action(record)[0] is not None:
        return "#cfe2ff"  # Revista: azul tem prioridade.
    return "#f8d7da" if float(record.get("revert_risk") or 0) > 0.95 else "#fff3cd"



def ptwiki_account_block_state(username):
    """Retorna o estado atual de bloqueio total da conta na ptwiki.

    Não bloqueada: nenhum bloqueio ativo.
    Bloqueada temporariamente: bloqueio ativo com expiração definida.
    Bloqueada por tempo indefinido: bloqueio ativo sem expiração (infinity/indefinite/never).
    Em falha de consulta, retorna None para não publicar um estado possivelmente incorreto.
    """
    username = str(username or "").strip()
    if not username:
        return None
    try:
        _, data = wikimedia_api_get({
            "action": "query",
            "format": "json",
            "formatversion": 2,
            "list": "blocks",
            "bkusers": username,
            "bklimit": 1,
            "bkprop": "user|expiry|restrictions",
        }, timeout=25)
        if data.get("error"):
            return None
        blocks = (data.get("query") or {}).get("blocks") or []
        if not blocks:
            return "não bloqueada"
        block = blocks[0] if isinstance(blocks[0], dict) else {}
        expiry = str(block.get("expiry") or "").strip().lower()
        if expiry in ("infinity", "indefinite", "infinite", "never"):
            return "bloqueada por tempo indefinido"
        return "bloqueada temporariamente"
    except Exception as exc:
        print("⚠️ Falha ao consultar estado de bloqueio para alto risco:",
              safe_exception(exc))
        return None


def refresh_pending_high_risk_block_states():
    """Atualiza o estado de bloqueio somente enquanto o caso está pendente.

    Depois de qualquer desfecho, o último valor salvo fica congelado.
    """
    with posted_edits_lock:
        live_snapshot = [dict(x) for x in posted_edits.values()]
    pending = [
        x for x in select_high_risk_records(live_snapshot)
        if high_risk_action(x)[0] is None
    ]
    if not pending:
        return False

    by_user = {}
    for record in pending:
        username = str(record.get("username") or "").strip()
        if username and username not in by_user:
            by_user[username] = ptwiki_account_block_state(username)

    changed = False
    with posted_edits_lock:
        for record in pending:
            revision_id = str(record.get("revision_id") or "")
            live = posted_edits.get(revision_id)
            if not isinstance(live, dict) or high_risk_action(live)[0] is not None:
                continue
            state = by_user.get(str(live.get("username") or "").strip())
            if state is not None and live.get("account_block_state") != state:
                live["account_block_state"] = state
                changed = True
    if changed:
        save_posted_edits()
    return changed


def build_high_risk_edit_line(record, pattern_model=None, include_pattern=True, *, label_seen=False):
    revision_id = int(record["revision_id"])
    username = str(record.get("username") or "Desconhecido")
    title = str(record.get("title") or "Sem título")
    risk = float(record.get("revert_risk") or 0)
    revision_timestamp = record.get("revision_timestamp")
    try:
        if isinstance(revision_timestamp, (int, float)):
            revision_moment = datetime.fromtimestamp(float(revision_timestamp), timezone.utc)
        elif revision_timestamp:
            revision_moment = datetime.fromisoformat(str(revision_timestamp).replace("Z", "+00:00")).astimezone(timezone.utc)
        else:
            revision_moment = datetime.fromtimestamp(float(record.get("posted_at") or 0), timezone.utc)
        revision_iso = revision_moment.strftime("%Y-%m-%dT%H:%M:%SZ")
        revision_mw = revision_moment.strftime("%Y-%m-%d %H:%M:%S")
        compact_time = revision_moment.strftime("%d/%m/%Y<br>%H:%M:%S UTC")
    except (TypeError, ValueError, OverflowError):
        revision_iso = ""
        revision_mw = ""
        compact_time = ""

    byte_delta = record.get("byte_delta")
    if isinstance(byte_delta, (int, float)) and not isinstance(byte_delta, bool):
        byte_delta = int(byte_delta)

    risk_badge_bg = "#b32424" if risk > 0.95 else "#ac6600"
    risk_badge = (
        f'<div class="telesgram-risk-column" style="position:absolute; top:0.45em; right:0.90em; '
        f'width:4.35em; text-align:center; box-sizing:border-box">'
        f'<span class="telesgram-risk-badge" style="width:3.55em; height:3.55em; margin:0 auto; '
        f'display:flex; align-items:center; justify-content:center; box-sizing:border-box; '
        f'border:1px solid rgba(0,0,0,.22); border-radius:4px; background:{risk_badge_bg}; '
        f'color:#fff; font-weight:bold; font-size:185%; line-height:1">{risk:.0%}</span>'
        + (f'<span class="telesgram-card-date" style="display:block; margin-top:0.38em; '
           f'color:#54595d; font-size:88%; line-height:1.25; white-space:nowrap">'
           f'{compact_time}</span>' if compact_time else "")
        + '</div>'
    )
    cope_b = record.get("cope_b")
    cope_b_status = ""
    if isinstance(cope_b, dict) and cope_b.get("label") in ("0", "1"):
        cope_word = "positivo" if cope_b.get("label") == "1" else "negativo"
        cope_b_status = f"CoPE-B: {cope_word}"
        try:
            cope_b_status += f" (confiança {round(float(cope_b.get('confidence')) * 100)}%)"
        except (TypeError, ValueError):
            pass

    preview = "" if record.get("wiki_hide_preview") or record.get("status") == "deleted" else high_risk_diff_excerpt(record)
    action, actor, _ = high_risk_action(record)
    record_status = record.get("status")
    false_positive_available = (high_risk_false_positive_is_available(record)
        and not record.get("false_positive_at")
        and record_status in (None, "pending", "manual_clean", "verification_inconclusive"))
    false_positive_deadline = high_risk_false_positive_deadline(record)
    false_positive_until = (
        datetime.fromtimestamp(false_positive_deadline, timezone.utc).strftime(
            "%Y-%m-%dT%H:%M:%SZ"
        )
        if false_positive_deadline > 0 else ""
    )
    # Inconclusive cases remain pending. The page's action script uses this
    # data attribute to decide whether to render manual-review controls.
    template_status = (
        "pending" if record_status in (None, "verification_inconclusive")
        else record_status
    )
    if record_status == "verification_inconclusive":
        status_text = "Verificação inconclusiva · continua pendente"
    elif action:
        status_text = (
            f"{action} por {high_risk_account_link(actor)}" if actor else action
        )
        if label_seen:
            status_text = "Visto · " + status_text
    elif false_positive_available:
        status_text = "Pendente de revisão"
    else:
        status_text = "Pendente de revisão · prazo para falso positivo encerrado"
    if record_status == "manual_clean" and record.get("false_positive_at"):
        status_text += " · Falso positivo reportado"
    pattern_line = high_risk_pattern_annotation(record, pattern_model or {}) if include_pattern else ""
    background = high_risk_background(record)
    timer_wikitext = ""
    if not action and revision_mw:
        timer_wikitext = (
            '<span class="telesgram-age-timer" '
            f'data-telesgram-timestamp="{revision_iso}">'
            '{{#expr:floor(({{#time:U}}-{{#time:U|' + revision_mw + '}})/60)}} min</span>'
        )

    def tpl(value):
        # Isola a sintaxe estrutural do wikitext sem transformar novamente
        # entidades HTML já produzidas pela prévia (&#91;, &lt; etc.).
        # Assim elas continuam seguras durante a expansão da predefinição,
        # mas são exibidas ao leitor como os caracteres originais.
        text = str(value or "")
        text = text.replace("|", "&#124;")
        text = text.replace("{", "&#123;").replace("}", "&#125;")
        return text

    edit_summary = "" if record.get("wiki_hide_summary") else " ".join(str(record.get("edit_comment") or "").split())
    if edit_summary and edit_summary != "Sem resumo":
        # O sumário é texto do editor. Evite marcação wiki e autolinks.
        edit_summary = wiki_preview_spam_safe_text(wiki_safe_text(edit_summary)).replace("_", "&#95;").replace("~", "&#126;")
    else:
        edit_summary = ""

    return (
        "{{" + WIKI_HIGH_RISK_ENTRY_TEMPLATE_TITLE
        + f"|revid={revision_id}|status={tpl(wiki_safe_text(template_status))}"
        + f"|reviewer={tpl(wiki_safe_text(record.get('manual_reviewer') or ''))}|timestamp={tpl(revision_iso)}"
        + f"|falsepos_available={'1' if false_positive_available else '0'}|falsepos_until={tpl(false_positive_until)}"
        + f"|background={tpl(background)}|risk_bg={tpl(risk_badge_bg)}|risk={risk:.0%}|date={tpl(compact_time)}"
        + (f"|edit_summary={tpl(edit_summary)}" if edit_summary else "")
        + f"|cope_b_status={tpl(cope_b_status)}"
        + f"|article_title={tpl(wiki_safe_text(title))}|username={tpl(wiki_safe_text(username))}"
        + f"|byte_delta={tpl(int(byte_delta) if isinstance(byte_delta, (int, float)) and not isinstance(byte_delta, bool) else '')}|preview={tpl(preview)}"
        + f"|state={tpl(status_text)}|account_state={tpl(wiki_safe_text(record.get('account_block_state')) if record.get('account_block_state') else '')}"
        + f"|pattern={tpl(pattern_line)}|timer_timestamp={tpl(revision_iso)}}}}}"
    )

def select_high_risk_records(records):
    eligible = []
    for record in records:
        try:
            revision_id = int(record.get("revision_id"))
        except (TypeError, ValueError):
            continue
        try:
            risk = float(record.get("revert_risk"))
            if not math.isfinite(risk):
                risk = None
        except (TypeError, ValueError, OverflowError):
            risk = None
        cope_b = record.get("cope_b")
        cope_b_positive = isinstance(cope_b, dict) and cope_b.get("label") == "1"
        # O limiar Revert Risk continua estrito; um CoPE-B positivo também
        # qualifica o registro independentemente do percentual.
        if not cope_b_positive and (risk is None or risk <= WIKI_HIGH_RISK_THRESHOLD):
            continue
        record["revert_risk"] = risk
        record["revision_id"] = revision_id
        eligible.append(record)

    eligible.sort(
        key=lambda item: (
            1 if high_risk_action(item)[0] is None else 0,
            float(item.get("revert_risk") or 0),
            float(item.get("posted_at") or 0),
        ),
        reverse=True,
    )

    return eligible


def high_risk_header_transclusion():
    return "{{" + WIKI_HIGH_RISK_HEADER_TITLE + "}}"


def build_high_risk_entry_template_wikitext():
    return (
        '<div class="telesgram-high-risk-entry" id="revisao-{{{revid|}}}" '
        'data-telesgram-revid="{{{revid|}}}" '
        'data-telesgram-status="{{{status|pending}}}" '
        'data-telesgram-reviewer="{{{reviewer|}}}" '
        'data-telesgram-timestamp="{{{timestamp|}}}" '
        'data-telesgram-falsepos-available="{{{falsepos_available|0}}}" '
        'data-telesgram-falsepos-until="{{{falsepos_until|}}}" '
        'style="position:relative; background:{{{background|#fff}}}; border:1px solid #a2a9b1; '
        'border-radius:4px; padding:0.55em 6.5em 0.55em 0.75em; min-height:6.2em; '
        'margin:0.35em 0 0.85em 0; line-height:1.35; overflow:hidden; '
        'box-shadow:0 2px 2px rgba(0,0,0,.08)">'
        '<div class="telesgram-risk-column" style="position:absolute; top:0.45em; right:0.90em; '
        'width:4.35em; text-align:center; box-sizing:border-box">'
        '<span class="telesgram-risk-badge" style="width:3.55em; height:3.55em; margin:0 auto; '
        'display:flex; align-items:center; justify-content:center; box-sizing:border-box; '
        'border:1px solid rgba(0,0,0,.22); border-radius:4px; background:{{{risk_bg|#ac6600}}}; '
        'color:#fff; font-weight:bold; font-size:185%; line-height:1">{{{risk|-}}}</span>'
        '{{#if:{{{date|}}}|<span class="telesgram-card-date" style="display:block; margin-top:0.38em; '
        'color:#54595d; font-size:88%; line-height:1.25; white-space:nowrap">{{{date}}}</span>}}</div>'
        '<div style="padding-right:5.2em; margin-bottom:0.3em">'
        '<small>Artigo:</small> <b>[[{{{article_title|}}}|{{{article_title|}}}]]</b>'
        '{{#if:{{{byte_delta|}}}| <span style="color:{{#ifexpr:{{{byte_delta}}} > 0|#14866d|'
        '{{#ifexpr:{{{byte_delta}}} < 0|#b32424|#54595d}}}}">'
        '({{#ifexpr:{{{byte_delta}}} > 0|+}}{{{byte_delta}}} bytes)</span>}}</div>'
        '<table style="width:100%; max-width:100%; table-layout:fixed; border-collapse:separate; '
        'border-spacing:0"><tr>'
        '<td style="width:33.33%; padding:0.18em; box-sizing:border-box">[[Special:Diff/{{{revid|}}}|'
        '<span style="display:block; width:100%; box-sizing:border-box; padding:0.42em 0.35em; '
        'border:1px solid #2a4b8d; border-radius:4px; background:#3366cc; color:#fff; '
        'font-weight:bold; text-align:center; line-height:1.15; white-space:nowrap">Diff</span>]]</td>'
        '<td style="width:33.33%; padding:0.18em; box-sizing:border-box">[[Special:History/{{{article_title|}}}|'
        '<span style="display:block; width:100%; box-sizing:border-box; padding:0.42em 0.35em; '
        'border:1px solid #54595d; border-radius:4px; background:#72777d; color:#fff; '
        'font-weight:bold; text-align:center; line-height:1.15; white-space:nowrap">Histórico</span>]]</td>'
        '<td style="width:33.33%; padding:0.18em; box-sizing:border-box"><div class="telesgram-selet-slot"></div></td>'
        '</tr></table>'
        '<div style="padding-right:5.2em; margin-top:0.35em"><small>Conta: '
        '[[User:{{{username|}}}|{{{username|}}}]]</small></div>'
        '<table style="width:100%; max-width:100%; table-layout:fixed; border-collapse:separate; '
        'border-spacing:0"><tr>'
        '<td style="width:33.33%; padding:0.18em; box-sizing:border-box">[[User talk:{{{username|}}}|'
        '<span style="display:block; width:100%; box-sizing:border-box; padding:0.42em 0.35em; '
        'border:1px solid #563b70; border-radius:4px; background:#72538c; color:#fff; '
        'font-weight:bold; text-align:center; line-height:1.15; white-space:nowrap">Discussão</span>]]</td>'
        '<td style="width:33.33%; padding:0.18em; box-sizing:border-box">[[Special:Contributions/{{{username|}}}|'
        '<span style="display:block; width:100%; box-sizing:border-box; padding:0.42em 0.35em; '
        'border:1px solid #0f6b56; border-radius:4px; background:#14866d; color:#fff; '
        'font-weight:bold; text-align:center; line-height:1.15; white-space:nowrap">Contribuições</span>]]</td>'
        '<td style="width:33.33%; padding:0.18em; box-sizing:border-box"><span class="plainlinks">'
        '[{{fullurl:Special:Block|wpTarget={{urlencode:{{{username|}}}}}}} '
        '<span style="display:block; width:100%; box-sizing:border-box; padding:0.42em 0.35em; '
        'border:1px solid #8f1d1d; border-radius:4px; background:#b32424; color:#fff; '
        'font-weight:bold; text-align:center; line-height:1.15; white-space:nowrap">Bloquear</span>]</span></td>'
        '</tr></table><br>'
        '{{#if:{{{edit_summary|}}}|<div class="telesgram-edit-summary" '
        'style="margin:0 0 .45em; padding:.38em .55em; border:1px solid #a2a9b1; '
        'background:#f8f9fa; color:#202122; overflow-wrap:anywhere">'
        '<b>Sumário da edição</b><br>{{{edit_summary}}}</div>}}'
        '{{#if:{{{preview|}}}|{{{preview}}}<br>}}'
        '<div style="display:flex; align-items:baseline; justify-content:space-between; gap:1em; '
        'flex-wrap:wrap"><small>\'\'\'Estado:\'\'\' {{{state|Pendente de revisão}}}</small>'
        '{{#if:{{{account_state|}}}|<small style="margin-left:auto; text-align:right; white-space:nowrap">'
        '\'\'\'Conta:\'\'\' {{{account_state}}}</small>}}</div>'
        '{{#if:{{{cope_b_status|}}}|<div style="margin-top:0.28em; padding-right:5.2em; color:#54595d; '
        'font-size:90%; overflow-wrap:anywhere"><small>{{{cope_b_status}}}</small></div>}}'
        '{{#if:{{{pattern|}}}|<br>{{{pattern}}}}}'
        '{{#if:{{{timer_timestamp|}}}|<div class="telesgram-timer-source" style="display:none">'
        '<span class="telesgram-age-timer" data-telesgram-timestamp="{{{timer_timestamp}}}">0 min</span></div>}}'
        '</div><noinclude>Estrutura reutilizável dos cartões de [[Usuário:TelesGramBot/Edições de alto risco]]. '
        'Gerenciada automaticamente pelo TelesGramBot.</noinclude>'
    )

def build_high_risk_page(records, heading, introduction, include_dynamic_learning=True, *, review_panel=False):
    eligible = select_high_risk_records(records)
    pattern_model = cached_high_risk_pattern_model() if include_dynamic_learning else {}
    pattern_counts = pattern_model.get("counts", {})
    lines = [
        "__NOINDEX__",
        high_risk_header_transclusion(),
        f"= {heading} =",
    ]
    if review_panel:
        lines.extend([
            build_high_risk_review_panel(),
            introduction,
            "",
            "Amarelo e vermelho: pendente · Azul: revisada.",
            '<div style="clear:both"></div>',
            "",
        ])
    else:
        lines.extend([
            introduction,
            "",
            "Amarelo: pendente (acima de 80% até 95%); vermelho: pendente (acima de 95%); azul: edição revista.",
        ])
    if include_dynamic_learning and not review_panel:
        lines.extend([
            "Treino experimental por contexto: reversão/eliminação e confirmação de edição indevida são exemplos de edições indevidas; patrulhamento, falso positivo e confirmação de edição legítima são exemplos de edições legítimas. "
            "Autorrevertidas e outros estados ficam fora do treino.",
            "A semelhança de padrões é informativa; não altera o risco calculado nem confirma sozinha o caso.",
            "",
        ])
        if pattern_model.get("ready"):
            lines.append(
                "''Base de padrões: "
                f"{pattern_counts.get('vandalismo', 0)} exemplos de edições incorretas e "
                f"{pattern_counts.get('sem_vandalismo', 0)} exemplos de edições válidas.''"
            )
        else:
            lines.append(
                "''Aprendizagem em fase inicial: "
                f"{pattern_counts.get('vandalismo', 0)} exemplos de edições incorretas e "
                f"{pattern_counts.get('sem_vandalismo', 0)} edições válidas; "
                f"mínimo de {HIGH_RISK_PATTERN_MIN_PER_CLASS} por classe para exibir semelhanças.''"
            )
        lines.append("")
    if eligible:
        lines.extend(
            build_high_risk_edit_line(
                record, pattern_model, include_pattern=include_dynamic_learning, label_seen=review_panel,
            )
            for record in eligible
        )
    else:
        lines.append("''Não há edições que atendam ao limiar neste momento.''")
    return "\n".join(lines) + "\n"


def load_high_risk_archive():
    global high_risk_archive
    loaded = load_json(HIGH_RISK_ARCHIVE_FILE, {})
    if not isinstance(loaded, dict):
        loaded = {}
    with high_risk_archive_lock:
        high_risk_archive = {
            str(key): value for key, value in loaded.items() if isinstance(value, dict)
        }


def save_high_risk_archive():
    with high_risk_archive_lock:
        atomic_write_json(HIGH_RISK_ARCHIVE_FILE, high_risk_archive)


def get_high_risk_false_positive_record(revision_id, now=None, *, allow_wiki_only=False):
    """Obtém ou reidrata o post enquanto a janela de sete dias estiver aberta.

    Retorna ``(record, state)``; state pode ser ``available``, ``expired`` ou
    ``not_found``. O arquivo de alto risco é a fonte de recuperação para cards
    que já tinham ultrapassado a antiga retenção de 48 horas. A revisão
    pela Wiki também pode usar um card sem publicação no Telegram.
    """
    key = str(int(revision_id))
    with high_risk_archive_lock:
        archived = high_risk_archive.get(key)
        archived = dict(archived) if isinstance(archived, dict) else None

    if not archived or archived.get("ptwiki_delay_verified") is not True or archived.get("wiki_removed"):
        return None, "not_found"
    if not high_risk_false_positive_is_available(archived, now=now):
        return None, "expired"

    with posted_edits_lock:
        live = posted_edits.get(key)
        if isinstance(live, dict):
            return dict(live), "available"

        if allow_wiki_only and (not archived.get("message_id") or not archived.get("base_message")):
            return archived, "available"

        try:
            recovered = {
                **archived,
                "revision_id": int(archived.get("revision_id") or key),
                "message_id": int(archived.get("message_id")),
                "posted_at": float(archived.get("posted_at")),
            }
        except (TypeError, ValueError, OverflowError):
            return None, "not_found"
        if not recovered.get("base_message"):
            return None, "not_found"
        posted_edits[key] = recovered
        return dict(recovered), "available"


def _high_risk_candidate_state():
    state = load_json(HIGH_RISK_CANDIDATES_FILE, {"schema_version": 1, "items": {}})
    if not isinstance(state, dict):
        state = {"schema_version": 1, "items": {}}
    items = state.get("items")
    if not isinstance(items, dict):
        items = {}
    state["schema_version"] = 1
    state["items"] = {
        str(key): value for key, value in items.items() if isinstance(value, dict)
    }
    return state


def _save_high_risk_candidate_state(state):
    atomic_write_json(HIGH_RISK_CANDIDATES_FILE, state)


def _event_revision_timestamp(change, *, fallback_to_now=True):
    raw = change.get("timestamp")
    try:
        value = float(raw)
        if value > 10_000_000_000:
            value /= 1000.0
        if math.isfinite(value) and value > 0:
            return value
    except (TypeError, ValueError, OverflowError):
        pass
    raw = ((change.get("meta") or {}).get("dt") if isinstance(change.get("meta"), dict) else None)
    try:
        if raw:
            return datetime.fromisoformat(str(raw).replace("Z", "+00:00")).timestamp()
    except (TypeError, ValueError, OverflowError):
        pass
    return time.time() if fallback_to_now else None


def enqueue_high_risk_candidate(change, result, diff, cope_b=None):
    """Persist a two-hour candidate independently from Telegram delivery."""
    if PTWIKI_HIGH_RISK_MODE == "off":
        return False
    try:
        revision_id = int((change.get("revision") or {}).get("new"))
    except (TypeError, ValueError, OverflowError):
        return False
    cope_b_positive = isinstance(cope_b, dict) and cope_b.get("label") == "1"
    try:
        risk = float(result.get("revert_risk"))
    except (TypeError, ValueError, OverflowError):
        risk = None
    if not cope_b_positive and (risk is None or risk <= WIKI_HIGH_RISK_THRESHOLD):
        return False
    if (not cope_b_positive and result.get("routine_text_adjustment")
            and result["score"] < VANDALISM_THRESHOLD):
        return False
    revision_timestamp = _event_revision_timestamp(change)
    byte_delta = None
    lengths = change.get("length")
    if isinstance(lengths, dict):
        old_length, new_length = lengths.get("old"), lengths.get("new")
        if isinstance(old_length, int) and isinstance(new_length, int):
            byte_delta = new_length - old_length
    now = time.time()
    candidate = {
        "revision_id": revision_id,
        "parent_revision_id": int((change.get("revision") or {}).get("old") or 0),
        "rcid": change.get("id"),
        "page_id": change.get("page_id"),
        "title": change.get("title"),
        "username": change.get("user"),
        "edit_comment": change.get("comment") or "Sem resumo",
        "revision_timestamp": revision_timestamp,
        "detected_at": now,
        "eligible_at": revision_timestamp + WIKI_HIGH_RISK_DELAY_SECONDS,
        "queued_at": now,
        "state": "waiting",
        "next_check_at": revision_timestamp + WIKI_HIGH_RISK_DELAY_SECONDS,
        "verification_attempts": 0,
        "revert_risk": risk,
        "cope_b": cope_b,
        "final_score": result.get("score"),
        "raw_score": result.get("raw_score"),
        "is_new_page": change.get("type") == "new",
        "new_page_legitimacy": result.get("new_page_legitimacy"),
        "diff_added": str((diff or {}).get("added") or "")[:MAX_DIFF_CHARS],
        "diff_removed": str((diff or {}).get("removed") or "")[:MAX_DIFF_CHARS],
        "risk_reasons": result.get("reason", ""),
        "byte_delta": byte_delta,
        "mode_at_enqueue": PTWIKI_HIGH_RISK_MODE,
    }
    key = str(revision_id)
    with high_risk_candidates_lock:
        state = _high_risk_candidate_state()
        existing = state["items"].get(key)
        if isinstance(existing, dict):
            # Never reopen a decision or move its original two-hour deadline.
            for field in ("state", "eligible_at", "queued_at", "next_check_at",
                          "verification_attempts", "decision", "decided_at",
                          "published_at", "approval_mode"):
                if field in existing:
                    candidate[field] = existing[field]
        state["items"][key] = candidate
        _save_high_risk_candidate_state(state)
    print("⏳ Alto risco colocado em espera de 2h:", revision_id, "|", candidate.get("title"))
    return True


def _candidate_posted_record(revision_id):
    with posted_edits_lock:
        record = posted_edits.get(str(revision_id))
        return dict(record) if isinstance(record, dict) else None


def _candidate_terminal_resolution(candidate):
    record = _candidate_posted_record(candidate.get("revision_id"))
    if not record:
        return None
    status = record.get("status")
    # "patrolled" is intentionally excluded: the legacy monitor does not
    # distinguish manual patrol from autopatrol. The patrol log below does.
    if status in {
        "reverted", "self_reverted", "deleted", "resolved_no_action",
        "false_positive", "manual_vandalism", "manual_clean",
    }:
        return {
            "decision": "suppress",
            "reason": status,
            "evidence": {
                "actor": record.get("reverted_by") or record.get("deleted_by")
                or record.get("resolved_by") or record.get("false_positive_by")
                or record.get("manual_reviewer"),
            },
        }
    return None


def _mw_timestamp(value):
    return datetime.fromtimestamp(float(value), timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def find_manual_patrol_event(candidate, now=None, max_pages=20):
    """Return (event, complete); only explicit non-auto patrol counts."""
    if now is None:
        now = time.time()
    params = {
        "action": "query", "format": "json", "formatversion": 2,
        "list": "logevents", "leaction": "patrol/patrol",
        "letitle": candidate.get("title"),
        "leprop": "title|user|timestamp|type|details",
        "lelimit": "max", "ledir": "newer",
        "lestart": _mw_timestamp(candidate.get("revision_timestamp") or candidate.get("detected_at") or now),
        "leend": _mw_timestamp(now),
    }
    for _page in range(max_pages):
        _response, data = wikimedia_api_get(params, timeout=30)
        if data.get("error"):
            raise RuntimeError("Falha no log de patrulhamento: " + str(data["error"]))
        for event in (data.get("query") or {}).get("logevents") or []:
            details = event.get("params") or {}
            try:
                curid = int(details.get("curid") or details.get("cur_id") or 0)
            except (TypeError, ValueError, OverflowError):
                curid = 0
            auto = details.get("auto")
            if (
                curid == int(candidate["revision_id"])
                and event.get("action") == "patrol"
                and auto in (False, 0, "", None)
            ):
                return event, True
        continuation = (data.get("continue") or {}).get("lecontinue")
        if not continuation:
            return None, True
        params["lecontinue"] = continuation
    return None, False


def _revision_validation_context(candidate):
    revision_id = int(candidate["revision_id"])
    _response, data = wikimedia_api_get({
        "action": "query", "format": "json", "formatversion": 2,
        "prop": "revisions", "revids": revision_id,
        "rvprop": "ids|timestamp|sha1|tags|user",
    }, timeout=30)
    if data.get("error"):
        raise RuntimeError("Falha ao consultar revisão original: " + str(data["error"]))
    pages = (data.get("query") or {}).get("pages") or []
    if not pages or not (pages[0].get("revisions") or []):
        return {"state": "hidden_or_missing"}
    page = pages[0]
    original = page["revisions"][0]
    if original.get("sha1hidden") or not original.get("sha1"):
        return {"state": "hidden_or_missing"}
    page_id = int(page.get("pageid") or candidate.get("page_id") or 0)
    if not page_id:
        return {"state": "hidden_or_missing"}
    _response, current_data = wikimedia_api_get({
        "action": "query", "format": "json", "formatversion": 2,
        "prop": "revisions", "pageids": page_id, "rvlimit": 1,
        "rvprop": "ids|timestamp|sha1|tags|user",
    }, timeout=30)
    if current_data.get("error"):
        raise RuntimeError("Falha ao consultar revisão atual: " + str(current_data["error"]))
    current_pages = (current_data.get("query") or {}).get("pages") or []
    if not current_pages or current_pages[0].get("missing") is True or "missing" in current_pages[0]:
        return {"state": "deleted", "original": original, "page": page}
    current_revisions = current_pages[0].get("revisions") or []
    if not current_revisions:
        return {"state": "deleted", "original": original, "page": page}
    current = current_revisions[0]
    parent_id = int(original.get("parentid") or candidate.get("parent_revision_id") or 0)
    parent = None
    if parent_id:
        _response, parent_data = wikimedia_api_get({
            "action": "query", "format": "json", "formatversion": 2,
            "prop": "revisions", "revids": parent_id, "rvprop": "ids|sha1|timestamp",
        }, timeout=30)
        parent_pages = (parent_data.get("query") or {}).get("pages") or []
        parent_revisions = parent_pages[0].get("revisions") if parent_pages else []
        parent = parent_revisions[0] if parent_revisions else None
    return {
        "state": "available", "page": page, "original": original,
        "current": current, "parent": parent, "parent_id": parent_id,
    }


def _significant_tokens(value):
    return {
        token.casefold() for token in re.findall(r"[^\W_]{3,}", str(value or ""), flags=re.UNICODE)
    }


def _token_survival_ratio(original, current):
    original_tokens = _significant_tokens(original)
    if len(original_tokens) < 3:
        return None
    current_tokens = _significant_tokens(current)
    return len(original_tokens & current_tokens) / len(original_tokens)


def _later_edit_relevance(candidate, context):
    original = context["original"]
    current = context["current"]
    if int(current.get("revid") or 0) == int(candidate["revision_id"]):
        return "relevant", {"current_revid": current.get("revid"), "unchanged": True}
    parent = context.get("parent")
    if parent and current.get("sha1") == parent.get("sha1"):
        return "superseded", {"current_revid": current.get("revid"), "exact_parent_restore": True}
    if candidate.get("is_new_page") or not context.get("parent_id"):
        current_content = _revision_content_for_diff(current.get("revid"))
        ratios = [_token_survival_ratio(candidate.get("diff_added"), current_content)]
    else:
        net = get_revision_diff(context["parent_id"], current.get("revid"))
        ratios = [
            _token_survival_ratio(candidate.get("diff_added"), net.get("added")),
            _token_survival_ratio(candidate.get("diff_removed"), net.get("removed")),
        ]
    measurable = [value for value in ratios if value is not None]
    evidence = {"current_revid": current.get("revid"), "survival_ratios": measurable}
    if not measurable:
        return "defer", evidence
    if max(measurable) >= 0.50:
        return "relevant", evidence
    if all(value <= 0.15 for value in measurable):
        return "superseded", evidence
    return "defer", evidence


def evaluate_high_risk_candidate(candidate, now=None):
    """Return publish/suppress/defer with affirmative evidence."""
    if now is None:
        now = time.time()
    terminal = _candidate_terminal_resolution(candidate)
    if terminal:
        return terminal
    context = _revision_validation_context(candidate)
    if context["state"] in {"hidden_or_missing", "deleted"}:
        return {"decision": "suppress", "reason": context["state"]}
    # A revision keeps its ID after a page move. Check both the event title and
    # the current title so a patrol performed after the move is not missed.
    patrol_titles = [candidate.get("title"), (context.get("page") or {}).get("title")]
    for patrol_title in dict.fromkeys(title for title in patrol_titles if title):
        patrol_candidate = {**candidate, "title": patrol_title}
        patrol, patrol_complete = find_manual_patrol_event(patrol_candidate, now=now)
        if not patrol_complete:
            return {"decision": "defer", "reason": "patrol_log_incomplete"}
        if patrol:
            return {
                "decision": "suppress", "reason": "manually_patrolled",
                "evidence": {"actor": patrol.get("user"), "timestamp": patrol.get("timestamp")},
            }
    original_tags = set(context["original"].get("tags") or [])
    if "mw-reverted" in original_tags:
        return {"decision": "suppress", "reason": "reverted_tag"}
    relevance, evidence = _later_edit_relevance(candidate, context)
    if relevance == "superseded":
        return {"decision": "suppress", "reason": "superseded", "evidence": evidence}
    if relevance == "defer":
        return {"decision": "defer", "reason": "later_edit_ambiguous", "evidence": evidence}
    return {"decision": "publish", "reason": "still_unreviewed", "evidence": evidence}


def _archive_approved_candidate(candidate):
    revision_id = str(candidate["revision_id"])
    record = dict(candidate)
    posted = _candidate_posted_record(revision_id)
    if posted:
        record.update({key: value for key, value in posted.items() if value is not None})
    record["revision_id"] = int(candidate["revision_id"])
    record["revision_timestamp"] = candidate.get("revision_timestamp")
    record["posted_at"] = candidate.get("detected_at") or time.time()
    record["status"] = None
    record["ptwiki_delay_verified"] = True
    record["ptwiki_verified_at"] = candidate.get("last_checked_at") or time.time()
    record["ptwiki_verification"] = candidate.get("decision")
    record["archive_date"] = high_risk_record_date(record)
    with high_risk_archive_lock:
        previous = high_risk_archive.get(revision_id) or {}
        if previous.get("wiki_removed") or previous.get("false_positive_at"):
            return
        for field in ("wiki_hide_summary", "wiki_hide_preview", "wiki_visibility_oldids"):
            if previous.get(field):
                record[field] = previous[field]
        high_risk_archive[revision_id] = record
    save_high_risk_archive()
    queue_high_risk_daily_archive_update(
        record["archive_date"],
        "Publicando revisão aprovada no arquivo de " + record["archive_date"],
    )


def _archive_deferred_candidate(candidate, result, now=None):
    """Keep delayed cases visible when verification is inconclusive or terminal."""
    now = float(now if now is not None else time.time())
    revision_id = str(candidate["revision_id"])
    posted = _candidate_posted_record(revision_id)
    evidence = result.get("evidence") if isinstance(result, dict) else None
    if not isinstance(evidence, dict):
        evidence = {}

    reason = str((result or {}).get("reason") or "")
    reason_status = {
        "manually_patrolled": "patrolled",
        "reverted_tag": "reverted",
        "superseded": "resolved_no_action",
        "deleted": "deleted",
        "reverted": "reverted",
        "self_reverted": "self_reverted",
        "patrolled": "patrolled",
        "resolved_no_action": "resolved_no_action",
        "false_positive": "false_positive",
        "manual_vandalism": "manual_vandalism",
        "manual_clean": "manual_clean",
    }
    posted_status = posted.get("status") if isinstance(posted, dict) else None
    if posted_status and high_risk_action(posted)[0] is not None:
        status = posted_status
    elif result.get("decision") == "suppress" and reason in reason_status:
        status = reason_status[reason]
    else:
        # A defer, missing evidence, or unknown suppression is still pending.
        status = "verification_inconclusive"

    with high_risk_archive_lock:
        existing = high_risk_archive.get(revision_id)
        if existing and (existing.get("wiki_removed") or existing.get("false_positive_at")):
            return
        old = dict(existing) if isinstance(existing, dict) else {}
        record = dict(old or candidate)
        if not old:
            record.update({key: value for key, value in candidate.items() if value is not None})
            record["revision_id"] = int(candidate["revision_id"])
            record["revision_timestamp"] = candidate.get("revision_timestamp")
            record["posted_at"] = candidate.get("detected_at") or now
            record["archive_date"] = high_risk_record_date(record)
        if isinstance(posted, dict):
            record.update({key: value for key, value in posted.items() if value is not None})
        record["revision_id"] = int(candidate["revision_id"])
        record["revision_timestamp"] = candidate.get("revision_timestamp")
        record["status"] = status
        record["ptwiki_delay_verified"] = True
        record["ptwiki_verified_at"] = candidate.get("last_checked_at") or now
        record["ptwiki_verification"] = result
        record["last_checked_at"] = now
        # A data do arquivo pertence ao timestamp da revisão, não à data em
        # que a verificação terminou nem a uma data antiga persistida.
        record["archive_date"] = high_risk_record_date(record)

        if status == "verification_inconclusive":
            record["prepublish_status_inferred"] = True
        else:
            record.pop("prepublish_status_inferred", None)

        actor_fields = {
            "reverted": ("reverted_by", "reverted_at"),
            "patrolled": ("patrolled_by", "patrolled_at"),
            "deleted": ("deleted_by", "deleted_at"),
            "resolved_no_action": ("resolved_by", "resolved_at"),
            "false_positive": ("false_positive_by", "false_positive_at"),
            "manual_vandalism": ("manual_reviewer", "manual_reviewed_at"),
            "manual_clean": ("manual_reviewer", "manual_reviewed_at"),
        }
        actor_key, timestamp_key = actor_fields.get(status, (None, None))
        if actor_key and evidence.get("actor"):
            record[actor_key] = evidence["actor"]
        if timestamp_key and evidence.get("timestamp"):
            record[timestamp_key] = evidence["timestamp"]
        high_risk_archive[revision_id] = record
        changed = record != old

    if changed:
        save_high_risk_archive()
        queue_high_risk_daily_archive_update(
            record["archive_date"],
            "Arquivando revisão inconclusiva ou resolvida em " + record["archive_date"],
        )


def _cleanup_high_risk_candidate_state(state, now):
    cutoff = now - WIKI_HIGH_RISK_DECISION_RETENTION_SECONDS
    state["items"] = {
        key: item for key, item in state["items"].items()
        if item.get("state") in {"waiting", "verification_deferred", "approved"}
        or float(item.get("decided_at") or item.get("queued_at") or now) >= cutoff
    }


def process_due_high_risk_candidates(now=None, limit=10):
    if PTWIKI_HIGH_RISK_MODE == "off":
        return {"checked": 0, "approved": 0, "suppressed": 0, "deferred": 0}
    if now is None:
        now = time.time()
    with high_risk_candidates_lock:
        state = _high_risk_candidate_state()
        due = [
            dict(item) for item in state["items"].values()
            if item.get("state") in {"waiting", "verification_deferred"}
            and float(item.get("eligible_at") or float("inf")) <= now
            and float(item.get("next_check_at") or 0) <= now
        ]
    # Give every newly due candidate its first verification before retrying
    # older ambiguous cases. Retried items are ordered by their next due time,
    # not by the original eligible_at, so a large retry backlog cannot starve
    # fresh cards indefinitely.
    due.sort(key=lambda item: (
        0 if item.get("state") == "waiting" else 1,
        float(item.get("next_check_at") or item.get("eligible_at") or 0),
        float(item.get("eligible_at") or 0),
        int(item.get("revision_id") or 0),
    ))
    counts = {"checked": 0, "approved": 0, "suppressed": 0, "deferred": 0}
    for candidate in due[:limit]:
        counts["checked"] += 1
        try:
            result = evaluate_high_risk_candidate(candidate, now=now)
        except Exception as exc:
            result = {"decision": "defer", "reason": "verification_error", "error": safe_exception(exc)}
        decision = result.get("decision")
        key = str(candidate["revision_id"])
        approved_for_publication = False
        with high_risk_candidates_lock:
            state = _high_risk_candidate_state()
            live = state["items"].get(key)
            if not isinstance(live, dict) or live.get("state") not in {"waiting", "verification_deferred"}:
                continue
            live["verification_attempts"] = int(live.get("verification_attempts") or 0) + 1
            live["last_checked_at"] = now
            live["decision"] = result
            if decision == "publish":
                live["decided_at"] = now
                live["approval_mode"] = PTWIKI_HIGH_RISK_MODE
                if high_risk_publish_enabled():
                    live["state"] = "approved"
                    approved_for_publication = True
                    counts["approved"] += 1
                else:
                    live["state"] = "shadow_approved"
                    counts["approved"] += 1
            elif decision == "suppress":
                live["state"] = "suppressed"
                live["decided_at"] = now
                counts["suppressed"] += 1
            else:
                live["state"] = "verification_deferred"
                live["next_check_at"] = now + WIKI_HIGH_RISK_RETRY_SECONDS
                counts["deferred"] += 1
            _cleanup_high_risk_candidate_state(state, now)
            _save_high_risk_candidate_state(state)
            candidate = dict(live)
        if approved_for_publication:
            _archive_approved_candidate(candidate)
        elif decision in {"defer", "suppress"}:
            _archive_deferred_candidate(candidate, result, now=now)
        print("🧭 Revalidação de alto risco:", key, "→", candidate.get("state"), "|", result.get("reason"))
    return counts


def approved_high_risk_candidate_ids():
    with high_risk_candidates_lock:
        state = _high_risk_candidate_state()
        return sorted(
            int(item["revision_id"]) for item in state["items"].values()
            if item.get("state") == "approved" and item.get("approval_mode") == "publish"
        )


def high_risk_candidate_counts():
    with high_risk_candidates_lock:
        state = _high_risk_candidate_state()
        return dict(Counter(
            str(item.get("state") or "unknown")
            for item in state["items"].values()
        ))


def revalidate_approved_high_risk_candidates(now=None):
    """Recheck approved-but-not-yet-published candidates immediately before writing."""
    if now is None:
        now = time.time()
    ready = []
    changed_archive = False
    for revision_id in approved_high_risk_candidate_ids():
        with high_risk_candidates_lock:
            state = _high_risk_candidate_state()
            candidate = dict(state["items"].get(str(revision_id)) or {})
        if not candidate:
            continue
        try:
            result = evaluate_high_risk_candidate(candidate, now=now)
        except Exception as exc:
            result = {"decision": "defer", "reason": "prepublish_verification_error", "error": safe_exception(exc)}
        if result.get("decision") == "publish":
            ready.append(revision_id)
            continue
        with high_risk_candidates_lock:
            state = _high_risk_candidate_state()
            live = state["items"].get(str(revision_id))
            if not isinstance(live, dict) or live.get("state") != "approved":
                continue
            live["decision"] = result
            live["last_checked_at"] = now
            if result.get("decision") == "suppress":
                live["state"] = "suppressed"
                live["decided_at"] = now
            else:
                live["state"] = "verification_deferred"
                live["next_check_at"] = now + WIKI_HIGH_RISK_RETRY_SECONDS
            _save_high_risk_candidate_state(state)
        with high_risk_archive_lock:
            archived = high_risk_archive.get(str(revision_id))
            if (
                isinstance(archived, dict)
                and not archived.get("wiki_removed")
                and not archived.get("false_positive_at")
            ):
                posted = _candidate_posted_record(revision_id)
                posted_status = posted.get("status") if posted else None
                if posted_status and high_risk_action(posted)[0] is not None:
                    for field in (
                        "status", "reverted_by", "reverted_at", "patrolled_by",
                        "patrolled_at", "deleted_by", "deleted_at", "resolved_at",
                        "resolved_by", "false_positive_at", "false_positive_by",
                        "manual_reviewer", "manual_reviewed_at",
                    ):
                        if field in posted:
                            archived[field] = posted.get(field)
                    archived.pop("prepublish_status_inferred", None)
                else:
                    reason = str(result.get("reason") or "")
                    status_by_reason = {
                        "manually_patrolled": "patrolled",
                        "reverted_tag": "reverted",
                        "superseded": "resolved_no_action",
                        "deleted": "deleted",
                    }
                    if result.get("decision") == "suppress" and reason in {
                        "reverted", "self_reverted", "patrolled", "deleted",
                        "resolved_no_action", "false_positive",
                        "manual_vandalism", "manual_clean",
                    }:
                        archived["status"] = reason
                    else:
                        archived["status"] = status_by_reason.get(
                            reason, "verification_inconclusive"
                        )
                    archived["prepublish_status_inferred"] = True
                    evidence = result.get("evidence")
                    if not isinstance(evidence, dict):
                        evidence = {}
                    actor_fields = {
                        "reverted": ("reverted_by", "reverted_at"),
                        "patrolled": ("patrolled_by", "patrolled_at"),
                        "deleted": ("deleted_by", "deleted_at"),
                        "resolved_no_action": ("resolved_by", "resolved_at"),
                        "false_positive": ("false_positive_by", "false_positive_at"),
                        "manual_vandalism": ("manual_reviewer", "manual_reviewed_at"),
                        "manual_clean": ("manual_reviewer", "manual_reviewed_at"),
                    }
                    actor_key, timestamp_key = actor_fields.get(
                        archived["status"], (None, None)
                    )
                    if actor_key and evidence.get("actor"):
                        archived[actor_key] = evidence["actor"]
                    if timestamp_key and evidence.get("timestamp"):
                        archived[timestamp_key] = evidence["timestamp"]
                archived["last_checked_at"] = now
                archived_day = archived.get("archive_date")
                changed_archive = True
            else:
                archived_day = None
        if archived_day:
            queue_high_risk_daily_archive_update(
                archived_day,
                "Atualizando desfecho da revisão no arquivo de " + archived_day,
            )
    if changed_archive:
        save_high_risk_archive()
    return ready


VISIBILITY_REVIEW_FILE = data_path("ptwiki_card_visibility_review.json")
visibility_review_lock = threading.Lock()


def visibility_archive_removals(day, previous, new_text):
    fields = {"wiki_hide_summary": "edit_summary", "wiki_hide_preview": "preview"}
    with high_risk_archive_lock:
        flagged = {
            str(revision): {parameter for flag, parameter in fields.items() if record.get(flag)}
            for revision, record in high_risk_archive.items() if record.get("archive_date") == day
        }
    flagged = {revision: params for revision, params in flagged.items() if params}
    if not flagged:
        return {}

    def card_fields(text):
        cards = {}
        prefix = "{{" + WIKI_HIGH_RISK_ENTRY_TEMPLATE_TITLE + "|revid="
        for line in text.splitlines():
            if not line.startswith(prefix):
                continue
            revision, _, parameters = line[len(prefix):].partition("|")
            if revision in flagged:
                cards[revision] = {
                    name for name in flagged[revision]
                    if re.search(r"\|" + name + r"=[^|}]+", "|" + parameters)
                }
        return cards

    if previous is None:
        return {}
    after = card_fields(new_text)
    removed = {revision: params - after.get(revision, set()) for revision, params in card_fields(previous).items()}
    return {revision: params for revision, params in removed.items() if params}


def save_visibility_archive_removals(removals, base_revid):
    with high_risk_archive_lock:
        for revision, params in removals.items():
            record = high_risk_archive.get(revision)
            if record is not None:
                record.setdefault("wiki_visibility_oldids", {}).update(
                    {parameter: base_revid for parameter in params}
                )
        save_high_risk_archive()


def visibility_review_cases():
    """Read both new and previously detected flags without copying hidden text."""
    cases = {}
    with high_risk_archive_lock:
        for revision, record in high_risk_archive.items():
            reasons = [
                record[field] for field in ("wiki_hide_summary", "wiki_hide_preview")
                if record.get(field)
            ]
            if str(revision).isdigit() and reasons:
                cases[str(revision)] = (
                    record.get("archive_date"), reasons, record.get("title"),
                    dict(record.get("wiki_visibility_oldids") or {}),
                )
    return cases


def visibility_case_line(revision, case):
    day, reasons, title, oldids = case
    labels = {
        "sumario_indisponivel_ao_publico": "sumário indisponível",
        "sumario_ocultado_explicitamente": "sumário ocultado",
        "pagina_eliminada": "prévia retirada após eliminação da página",
        "diff_indisponivel_ao_publico": "prévia do diff indisponível",
    }
    description = " e ".join(labels.get(reason, "conteúdo retirado") for reason in reasons)
    article = html.escape(" ".join(str(title or "Página sem título registrado").split())[:180])
    line = f"• <b>{article}</b> · revisão {revision} — {description}"
    if isinstance(day, str) and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", day):
        archive = quote((WIKI_HIGH_RISK_ARCHIVE_PREFIX + day).replace(" ", "_"), safe=":/")
        url = f"https://pt.wikipedia.org/wiki/{archive}"
        anchor = f"#revisao-{revision}"
        links = [f'<a href="{url}{anchor}">Card · {day} UTC</a>',
                 f'<a href="{url}?action=history">Histórico do arquivo</a>']
        for oldid in sorted(set(oldids.values())):
            if isinstance(oldid, int) and oldid > 0:
                links.append(f'<a href="https://pt.wikipedia.org/w/index.php?oldid={oldid}{anchor}">Antes da retirada · {oldid}</a>')
        return line + "\n" + " · ".join(links)
    return line


def mark_visibility_other_cases_seen(cases):
    with visibility_review_lock:
        already_reviewed = load_json(VISIBILITY_REVIEW_FILE, {}).get("reviewed", {})
    candidates = {
        revision: reasons for revision, (_, reasons, _, _) in cases.items()
        if "sumario_ocultado_explicitamente" not in reasons
        and already_reviewed.get(revision) != reasons
    }
    # Os registros anteriores à 4.2.30 não distinguem ausência de ocultação.
    legacy_ids = {
        int(revision) for revision, reasons in candidates.items()
        if "sumario_indisponivel_ao_publico" in reasons
    }
    legacy = public_high_risk_revisions(legacy_ids)
    with visibility_review_lock:
        state = load_json(VISIBILITY_REVIEW_FILE, {})
        reviewed = state.setdefault("reviewed", {})
        completed = {
            revision: reasons for revision, reasons in candidates.items()
            if "commenthidden" not in legacy.get(int(revision), {})
            and reviewed.get(revision) != reasons
        }
        if completed:
            reviewed.update(completed)
            atomic_write_json(VISIBILITY_REVIEW_FILE, state)
    return len(completed)


def process_visibility_command(message, argument, *, mark_seen=False):
    chat_id = message["chat"]["id"]
    actor = (message.get("from") or {}).get("id")
    if actor != chat_id or not telegram_user_is_channel_admin(actor):
        send_telegram_message("Disponível no privado para administradores do canal.", chat_id=chat_id)
        return
    cases = visibility_review_cases()
    parts = argument.casefold().split()
    if mark_seen and parts == ["demais"]:
        try:
            count = mark_visibility_other_cases_seen(cases)
            response = f"Baixa em lote concluída: {count} caso(s). Consulte os restantes com /visibilidade."
        except Exception as exc:
            print("⚠️ Falha na baixa em lote da visibilidade:", type(exc).__name__)
            response = "Não foi possível concluir a baixa em lote. Tente /visto demais novamente."
        send_telegram_message(response, chat_id=chat_id)
        return
    usage = ("Use /visibilidade para listar, /visibilidade 2 para ver outra página, "
             "/visibilidade avisar ou /visibilidade silenciar para controlar avisos, "
             "/visibilidade ver ID para abrir um caso, /visto ID para dar baixa em um caso, ou /visto demais para baixa em lote.")
    with visibility_review_lock:
        state = load_json(VISIBILITY_REVIEW_FILE, {})
        reviewed = state.setdefault("reviewed", {})
        subscriptions = state.setdefault("subscriptions", {})
        if mark_seen:
            revision = parts[0] if len(parts) == 1 else ""
            if not re.fullmatch(r"[0-9]+", revision):
                response = "Use /visto ID para um caso ou /visto demais para baixa em lote."
            elif revision in cases:
                reviewed[revision] = cases[revision][1]
                atomic_write_json(VISIBILITY_REVIEW_FILE, state)
                response = f"Revisão {revision} marcada como checada."
            else:
                response = "Essa revisão não tem retirada registrada."
        elif parts in (["avisar"], ["silenciar"]):
            subscription = subscriptions.setdefault(str(actor), {})
            subscription["enabled"] = parts == ["avisar"]
            atomic_write_json(VISIBILITY_REVIEW_FILE, state)
            response = ("Avisos privados ativados para sumários ocultados."
                        if subscription["enabled"] else "Avisos privados silenciados.")
        elif len(parts) == 2 and parts[0] == "ver":
            case = cases.get(parts[1])
            response = visibility_case_line(parts[1], case) if case else "Essa revisão não tem retirada registrada."
        elif not parts or (len(parts) == 1 and re.fullmatch(r"[1-9][0-9]{0,6}", parts[0])):
            pending = sorted(
                (revision for revision, case in cases.items() if reviewed.get(revision) != case[1]),
                key=int, reverse=True,
            )
            page = int(parts[0]) if parts else 1
            last = max(1, (len(pending) + 7) // 8)
            if not pending:
                response = "Nenhuma retirada de conteúdo aguarda checagem."
            elif page > last:
                response = f"Página inexistente. Use /visibilidade {last}."
            else:
                ids = pending[(page - 1) * 8:page * 8]
                response = "\n".join([
                    f"<b>Retiradas a checar</b> · {len(pending)} · página {page}/{last}",
                    *(visibility_case_line(revision, cases[revision]) for revision in ids),
                    "Use /visto ID para dar baixa em um caso ou /visto demais para os casos sem ocultação explícita.",
                ])
        else:
            response = usage
    send_telegram_message(response, chat_id=chat_id, parse_mode="HTML")


def visibility_notice_cycle():
    with visibility_review_lock:
        state = load_json(VISIBILITY_REVIEW_FILE, {})
    subscriptions = state.get("subscriptions", {})
    enabled = [actor for actor, settings in subscriptions.items() if settings.get("enabled")]
    if not enabled:
        return
    cases = visibility_review_cases()
    reviewed = state.get("reviewed", {})
    reason = "sumario_ocultado_explicitamente"
    current_visibility = {}
    for actor in enabled:
        sent = subscriptions[actor].get("notified", {})
        fresh = {
            revision: [reason] for revision, case in cases.items()
            if reason in case[1] and reason not in reviewed.get(revision, [])
            and reason not in sent.get(revision, [])
        }
        if not fresh or not telegram_user_is_channel_admin(int(actor)):
            continue
        # A revisão pode ter sido eliminada entre a detecção e o envio.
        unchecked = {int(revision) for revision in fresh} - current_visibility.keys()
        if unchecked:
            public = public_high_risk_revisions(unchecked)
            current_visibility.update({
                revision: "commenthidden" in public.get(revision, {})
                for revision in unchecked
            })
        fresh = {revision: reasons for revision, reasons in fresh.items() if current_visibility[int(revision)]}
        if not fresh:
            continue
        sample = sorted(fresh, key=int, reverse=True)[:4]
        lines = []
        for revision in sample:
            day, _, title, oldids = cases[revision]
            summary_oldid = {"edit_summary": oldids["edit_summary"]} if "edit_summary" in oldids else {}
            lines.append(visibility_case_line(revision, (day, [reason], title, summary_oldid)))
        notice = "\n".join([
            f"🔒 <b>Sumários ocultados a checar: {len(fresh)}</b>",
            *lines,
            "Abra /visibilidade para ver a lista de pendências.",
        ])
        if send_telegram_message(notice, chat_id=int(actor), parse_mode="HTML"):
            with visibility_review_lock:
                current = load_json(VISIBILITY_REVIEW_FILE, {})
                settings = current.get("subscriptions", {}).get(actor)
                if settings is not None:
                    settings.setdefault("notified", {}).update(fresh)
                    atomic_write_json(VISIBILITY_REVIEW_FILE, current)


def visibility_notice_worker():
    while True:
        try:
            visibility_notice_cycle()
        except Exception as exc:
            print("⚠️ Avisos privados de visibilidade:", safe_exception(exc))
        time.sleep(30)


def public_high_risk_revisions(revision_ids):
    revisions = {}
    ordered = sorted(set(revision_ids))
    for start in range(0, len(ordered), 50):
        batch = ordered[start:start + 50]
        _, data = wikimedia_api_get({
            "action": "query", "format": "json", "formatversion": 2,
            "prop": "revisions", "revids": "|".join(map(str, batch)),
            "rvprop": "ids|comment|sha1",
        }, timeout=15, require_auth_when_available=False)
        query = data.get("query")
        if not isinstance(query, dict) or data.get("error") or data.get("continue"):
            raise RuntimeError("Não foi possível verificar a visibilidade pública das revisões")
        revisions.update({
            rev["revid"]: rev
            for page in query.get("pages", [])
            for rev in page.get("revisions", [])
        })
    return revisions


def refresh_high_risk_card_visibility(records):
    """Checks both sides of a diff as a logged-out reader."""
    candidates = [
        record for record in records if not record.get("wiki_removed") and (
            (not record.get("wiki_hide_summary") and record.get("edit_comment") not in (None, "", "Sem resumo"))
            or (not record.get("wiki_hide_preview") and (record.get("diff_added") or record.get("diff_removed")))
        )
    ]
    revisions = public_high_risk_revisions(int(record["revision_id"]) for record in candidates)
    parents = public_high_risk_revisions(
        revisions[int(record["revision_id"])]["parentid"]
        for record in candidates
        if revisions.get(int(record["revision_id"]), {}).get("sha1")
        and revisions[int(record["revision_id"])].get("parentid")
        and not record.get("wiki_hide_preview")
        and (record.get("diff_added") or record.get("diff_removed"))
    )
    changed = []
    with high_risk_archive_lock:
        for record in candidates:
            revision_id = int(record["revision_id"])
            revision = revisions.get(revision_id, {})
            parent_id = revision.get("parentid")
            hidden = {}
            if record.get("edit_comment") not in (None, "", "Sem resumo") and (
                "comment" not in revision or "commenthidden" in revision or "suppressed" in revision
            ):
                hidden["wiki_hide_summary"] = (
                    "sumario_ocultado_explicitamente"
                    if "commenthidden" in revision and record.get("status") != "deleted"
                    else "sumario_indisponivel_ao_publico"
                )
            if (record.get("diff_added") or record.get("diff_removed")) and (
                record.get("status") == "deleted"
                or not revision.get("sha1") or "sha1hidden" in revision or "texthidden" in revision
                or "suppressed" in revision or parent_id and (
                    not parents.get(parent_id, {}).get("sha1")
                    or "sha1hidden" in parents[parent_id] or "texthidden" in parents[parent_id]
                    or "suppressed" in parents[parent_id]
                )
            ):
                hidden["wiki_hide_preview"] = (
                    "pagina_eliminada" if record.get("status") == "deleted" else "diff_indisponivel_ao_publico"
                )
            archived = high_risk_archive.get(str(revision_id))
            for field, reason in hidden.items():
                record[field] = reason
                if archived is not None and not archived.get(field):
                    archived[field] = reason
                    changed.append((revision_id, archived.get("archive_date"), reason))
            if archived is not None:
                for field in ("wiki_hide_summary", "wiki_hide_preview"):
                    if archived.get(field):
                        record[field] = archived[field]
        if changed:
            save_high_risk_archive()
    for revision_id, day, reason in changed:
        print("🔒 CARD_VISIBILIDADE | revisão:", revision_id, "| arquivo UTC:", day or "—",
              "| motivo:", reason, "| revisar histórico do card, se necessário", flush=True)
    return {day for _, day, _ in changed if day}


def queue_high_risk_visibility_updates(records):
    for day in sorted(refresh_high_risk_card_visibility(records)):
        queue_high_risk_daily_archive_update(day, "Retirando conteúdo indisponível em revisões de alto risco")


def prepare_high_risk_write_item(item):
    """Refresh candidate-bearing text at the last safe point before an API edit."""
    if item.get("write_class") != "high_risk":
        return item
    prepared = dict(item)
    revalidate_approved_high_risk_candidates()
    sync_high_risk_archive()
    archived = ptwiki_publishable_high_risk_records()
    title = prepared.get("title")
    if title == WIKI_HIGH_RISK_TITLE:
        main_records = current_high_risk_main_page_records()
        eligible = select_high_risk_records(main_records)
        refresh_high_risk_card_visibility(eligible)
        prepared["text"] = build_high_risk_wikitext(records=eligible)
        prepared["main_counts"] = count_high_risk_pending(eligible)
        prepared["publication_revision_ids"] = [record["revision_id"] for record in eligible]
    elif title == WIKI_HIGH_RISK_SUMMARY_TITLE:
        prepared["text"] = build_high_risk_summary_wikitext(load_json(WIKI_WRITE_QUEUE_FILE, {})["published_main_counts"])
    elif title == WIKI_HIGH_RISK_HEADER_TITLE:
        prepared["text"] = build_high_risk_header_wikitext(archived)
    elif title == WIKI_HIGH_RISK_ARCHIVE_INDEX_TITLE:
        prepared["text"] = build_high_risk_archive_index_wikitext(archived)
    elif isinstance(title, str) and title.startswith(WIKI_HIGH_RISK_ARCHIVE_PREFIX):
        day = title[len(WIKI_HIGH_RISK_ARCHIVE_PREFIX):]
        try:
            valid_day = datetime.strptime(day, "%Y-%m-%d").strftime("%Y-%m-%d") == day
        except ValueError:
            valid_day = False
        if valid_day:
            day_records = select_high_risk_records([record for record in archived if record.get("archive_date") == day])
            refresh_high_risk_card_visibility(day_records)
            prepared["text"] = build_high_risk_daily_wikitext(day, day_records)
            prepared["publication_revision_ids"] = [
                record["revision_id"] for record in select_high_risk_records(day_records)
            ]
    return prepared


def mark_high_risk_candidates_published(revision_ids, published_at=None):
    published_at = float(published_at or time.time())
    wanted = {str(int(value)) for value in revision_ids}
    first_publications = {}
    changed = False
    with high_risk_candidates_lock:
        state = _high_risk_candidate_state()
        for key in wanted:
            item = state["items"].get(key)
            if isinstance(item, dict) and item.get("state") == "approved":
                item["state"] = "published"
                item["published_at"] = published_at
                first_publications[key] = published_at
                changed = True
            elif isinstance(item, dict) and item.get("published_at"):
                first_publications[key] = item["published_at"]
        if changed:
            _save_high_risk_candidate_state(state)
    archive_changed = False
    with high_risk_archive_lock:
        for key, stamp in first_publications.items():
            record = high_risk_archive.get(key)
            if isinstance(record, dict) and not record.get("wiki_removed") and not record.get("published_at"):
                record["published_at"] = stamp
                archive_changed = True
    if archive_changed:
        save_high_risk_archive()
    return changed


def sync_high_risk_archive():
    with posted_edits_lock:
        current = {str(key): dict(item) for key, item in posted_edits.items()}
    changed = False
    with high_risk_archive_lock:
        # Never introduce a new revision here. Admission to the public archive
        # happens only after the two-hour verifier approves the candidate.
        for revision_id, archived in list(high_risk_archive.items()):
            if archived.get("wiki_removed"):
                continue
            record = current.get(str(revision_id))
            if not isinstance(record, dict):
                continue
            updated = dict(archived)
            for key in (
                "username", "title", "status", "edit_comment", "diff_added",
                "diff_removed", "risk_reasons", "byte_delta", "reverted_by",
                "reverted_at", "patrolled_by", "patrolled_at", "deleted_by",
                "deleted_at", "resolved_at", "resolved_by", "false_positive_at",
                "false_positive_by", "manual_reviewer", "manual_reviewed_at",
                "manual_decision_revid", "manual_seen_revid", "manual_previous_status",
                "account_block_state", "prior_history",
            ):
                if key in record:
                    if key == "status" and (
                        record.get(key) is None and archived.get("prepublish_status_inferred") is True
                        or archived.get("status") in {"reverted", "self_reverted"}
                        and record.get(key) in {None, "patrolled", "verification_inconclusive"}
                    ):
                        continue
                    updated[key] = record.get(key)
                    if key == "status" and record.get(key):
                        updated.pop("prepublish_status_inferred", None)
            if updated != archived:
                high_risk_archive[str(revision_id)] = updated
                changed = True
    if changed:
        save_high_risk_archive()
    return changed


def normalize_high_risk_archive_dates():
    """Move any misdated local records back to the UTC day of their revision."""
    changed = False
    affected_days = set()
    with high_risk_archive_lock:
        for record in high_risk_archive.values():
            if not isinstance(record, dict) or record.get("wiki_removed"):
                continue
            expected_day = high_risk_record_date(record)
            current_day = str(record.get("archive_date") or "")
            if current_day == expected_day:
                continue
            if current_day:
                affected_days.add(current_day)
            affected_days.add(expected_day)
            record["archive_date"] = expected_day
            changed = True
    if changed:
        save_high_risk_archive()
        for day in sorted(affected_days):
            queue_high_risk_daily_archive_update(
                day,
                "Corrigindo data da revisão no arquivo de " + day,
            )
    return changed


def ptwiki_publishable_high_risk_records():
    """Exclude legacy TestWiki history that never passed the new delay gate."""
    with high_risk_archive_lock:
        return [
            dict(record) for record in high_risk_archive.values()
            if record.get("ptwiki_delay_verified") is True and not record.get("wiki_removed")
        ]


def queue_high_risk_daily_archive_update(day, summary=None, priority=True):
    """Queue the affected UTC day promptly whenever its archived content changes."""
    day = str(day or "")
    try:
        if datetime.strptime(day, "%Y-%m-%d").strftime("%Y-%m-%d") != day:
            return False
    except ValueError:
        return False
    records = ptwiki_publishable_high_risk_records()
    day_records = [record for record in records if record.get("archive_date") == day]
    revision_ids = [
        int(record["revision_id"]) for record in day_records
        if record.get("revision_id")
    ]
    return queue_high_risk_wiki_edit(
        WIKI_HIGH_RISK_ARCHIVE_PREFIX + day,
        build_high_risk_daily_wikitext(day, day_records),
        summary or "Sincronizando arquivo de " + day,
        priority=priority,
        publication_revision_ids=revision_ids,
    )


HIGH_RISK_MAIN_WINDOW_SECONDS = 24 * 60 * 60


def high_risk_wiki_card_headers(wikitext):
    template = re.escape(WIKI_HIGH_RISK_ENTRY_TEMPLATE_TITLE).replace(r"\ ", "[ _]+")
    return list(re.finditer(
        r"^[ \t]*\{\{[ \t]*" + template
        + r"[ \t]*\|[ \t]*revid[ \t]*=[ \t]*(\d+)(?=\s*(?:\||\}\}))([^\r\n]*)",
        wikitext,
        flags=re.MULTILINE,
    ))


def high_risk_card_replacement_is_safe(current, replacement, now, *, day=None):
    """Preserve published cards unless their removal is known to be intentional."""
    cutoff = now - HIGH_RISK_MAIN_WINDOW_SECONDS
    remaining_ids = {card[1] for card in high_risk_wiki_card_headers(replacement)}
    with high_risk_archive_lock:
        for card in high_risk_wiki_card_headers(current):
            record = high_risk_archive.get(card[1])
            if record and record.get("wiki_removed"):
                if card[1] in remaining_ids:
                    return False
                continue
            if card[1] in remaining_ids:
                continue
            if day:
                destination = (record or {}).get("archive_date")
                if ((record or {}).get("ptwiki_delay_verified") is True
                        and destination and destination != day
                        and high_risk_record_date(record) == destination):
                    continue
            else:
                field = re.search(r"\|timestamp=([^|]*)", card[2])
                revision_time = parse_mw_timestamp(field[1]) if field else None
                if revision_time is not None and revision_time < cutoff:
                    continue
            return False
    return True


def current_high_risk_main_page_records(now=None):
    """Keep pending and reviewed records on the main page for 24 hours."""
    records = ptwiki_publishable_high_risk_records()
    if now is None:
        now = time.time()
    cutoff = float(now) - HIGH_RISK_MAIN_WINDOW_SECONDS

    def main_page_record_is_recent(record):
        raw = record.get("revision_timestamp")
        try:
            if isinstance(raw, (int, float)):
                ts = float(raw)
            elif raw:
                ts = datetime.fromisoformat(str(raw).replace("Z", "+00:00")).timestamp()
            else:
                ts = float(record.get("posted_at") or 0)
        except (TypeError, ValueError, OverflowError):
            ts = float(record.get("posted_at") or 0)
        return ts >= cutoff

    return [record for record in records if main_page_record_is_recent(record)]


def build_review_panel_status():
    now = time.time()
    healthy, _, editing, _, state, _, _, _ = wiki_health_snapshot(now)
    if not editing or high_risk_writing_paused():
        label = "🟡 Publicação pausada"
    else:
        label = "🟢 Ativa" if healthy else "🔴 Instabilidade"
    notice = state.get("status_notice") or {}
    if notice.get("text"):
        label += f"<br />[[{WIKI_STATUS_TITLE}#Comunicado operacional|Comunicado ativo]]"
    return label + "\n"


def build_high_risk_review_panel():
    status = "{{" + WIKI_HIGH_RISK_PANEL_STATUS_TITLE + "}}"
    purge = "[{{fullurl:" + WIKI_HIGH_RISK_TITLE + "|action=purge}} Atualizar página]"
    lines = [
        '{| class="infobox plainlinks" style="width:18em;max-width:100%;float:right;margin:0 0 .7em 1em;"',
        '! style="text-align:center;" | Painel de revisão',
        "|-", f"| {status}<br />[[{WIKI_STATUS_TITLE}|Ver status completo]]",
        "|-", "| {{#invoke:TelesGramBot/Pendências|painel}}",
    ]
    lines.extend([
        "|-", f"| {purge} · [[{WIKI_HIGH_RISK_HELP_TITLE}|Ajuda para revisar]]",
        "|-", f"| [[{COPYVIO_TITLE}|Suspeitas de cópia]]",
        "|-", "| <small>Envie as avaliações selecionadas antes de atualizar.</small>", "|}",
    ])
    return "\n".join(lines)


def build_high_risk_help_wikitext():
    return f'''<!-- telesgrambot:guia-inicio -->
__NOINDEX__
[[{WIKI_HIGH_RISK_TITLE}|Voltar à lista de edições de alto risco]]

== Como revisar um card ==
# Abra o Diff para conferir o que foi acrescentado, retirado ou substituído. Use a prévia do card para localizar a mudança.
# Consulte o Histórico da página se houver edições posteriores. Abra Contribuições para entender a sequência de alterações da conta.
# Se for necessário agir na Wikipédia, use a ação apropriada. Ações do Selet abre as opções do script para quem o tem instalado. Registre a avaliação do card depois de conferir a edição.

== Por que a edição aparece ==
A lista reúne edições com Revert Risk acima de {WIKI_HIGH_RISK_THRESHOLD:.0%} ou classificadas como positivas pelo CoPE-B após a triagem. As candidatas aguardam pelo menos duas horas e são reavaliadas antes da publicação.
* Revert Risk estima a chance de reversão.
* CoPE-B aplica os critérios do detector à edição.
* Padrão IA indica semelhança com exemplos anteriores, sem alterar o risco calculado.
* Amarelo e vermelho indicam pendência. O vermelho corresponde a Revert Risk acima de 95%. Azul indica que o caso foi revisto ou resolvido, por exemplo por patrulhamento, reversão ou avaliação manual.

== Qual avaliação usar ==
* Edição legítima registra que a mudança era adequada, como uma atualização correta apoiada por fonte.
* Edição indevida registra que a alteração era inadequada, como uma remoção injustificada de conteúdo. Se precisar reverter, faça essa ação no artigo separadamente.
* Reportar falso positivo avalia o alerta do detector, por exemplo quando uma correção rotineira foi sinalizada como suspeita. Use enquanto o botão estiver disponível.
* A lixeira solicita a retirada do card da lista e do arquivo diário. Em Ocultações pendentes, no cabeçalho, acompanhe o caso e confira as revisões após o bot confirmar a retirada das versões atuais.

== Avaliação em lote ==
Selecione as avaliações nos cards, confira a seleção na barra acima da lista e clique em Enviar avaliações. Aguarde o resultado. Use Limpar seleção para descartar escolhas ainda não enviadas. Envie as avaliações antes de usar Atualizar página, que limpa o cache da Wikipédia.

== Painel, arquivo e suspeitas de cópia ==
* O painel mostra as pendências visíveis e o último estado publicado da lista. Os totais usam as faixas do Selet: amarelo abaixo de 90% ou sem pontuação, laranja de 90% a 94% e vermelho a partir de 95%, pelo percentual exibido. Para conferir a hora da última atualização do diagnóstico, abra Status.
* Arquivo por data leva aos cards de dias anteriores.
* [[{WIKI_STATUS_TITLE}|Status]] mostra informações sobre pausas, atrasos e comunicados.
* [[{COPYVIO_TITLE}|Suspeitas de cópia]] lista correspondências com fontes externas. Confira o diff, a fonte e a atribuição antes de avaliar.
<!-- telesgrambot:guia-fim -->
'''


def merge_high_risk_help_wikitext(current, guide):
    marker = r"<!-- telesgrambot:guia-inicio -->.*?<!-- telesgrambot:guia-fim -->"
    if re.search(marker, current, flags=re.S):
        return re.sub(marker, lambda _: guide.strip(), current, count=1, flags=re.S)
    if not current.strip() or current.strip() == legacy_high_risk_help_wikitext().strip():
        return guide
    return current.rstrip() + "\n\n" + guide


def legacy_high_risk_help_wikitext():
    return f'''__NOINDEX__
Voltar para [[{WIKI_HIGH_RISK_TITLE}|Edições de alto risco]].

== Por que uma edição aparece ==
A lista reúne edições com Revert Risk acima de {WIKI_HIGH_RISK_THRESHOLD:.0%} ou classificadas como positivas pelo CoPE-B após a triagem. As candidatas aguardam pelo menos duas horas e são reavaliadas antes da publicação. A semelhança com padrões aprendidos é informativa e não altera o risco.

== Como revisar ==
# Abra o Diff e confira as mudanças no contexto do artigo.
# Consulte o Histórico e as Contribuições da conta se precisar esclarecer o contexto.
# Use Ações do Selet para abrir as ações disponíveis quando o script estiver instalado.

== Qual avaliação usar ==
* Edição legítima registra que a alteração era adequada ao contexto.
* Edição indevida registra que a alteração era inadequada. A avaliação do card é independente da reversão no artigo.
* Reportar falso positivo indica que o alerta do detector foi inadequado. Use a opção enquanto estiver disponível no card.

== Avaliação em lote e cores ==
Selecione as avaliações nos cards e clique em Enviar avaliações na barra acima da lista. Confira o resultado antes de atualizar a página. Use Limpar seleção para descartar escolhas ainda não enviadas.
Os cards amarelos estão pendentes. Os vermelhos também estão pendentes e têm Revert Risk acima de 95%. Os azuis já foram revistos ou resolvidos. A lixeira exclui o card e também o remove do arquivo diário quando já estiver arquivado.

== Atalhos e arquivo ==
O painel mostra o estado da lista, a última verificação e as pendências visíveis. Ir ao primeiro pendente abre o primeiro card em aberto. Atualizar página solicita a limpeza do cache da wiki. Envie as avaliações antes de atualizar.
Use Arquivo por data para rever dias anteriores, [[{WIKI_STATUS_TITLE}|Status]] para verificar comunicados e [[{COPYVIO_TITLE}|Suspeitas de cópia]] para revisar correspondências com fontes externas.
'''


def build_high_risk_wikitext(now=None, records=None):
    visible = records if records is not None else current_high_risk_main_page_records(now=now)
    return "<!-- Painel: resumo da lista publicada -->\n" + card_history_wiki_notice() + build_high_risk_page(
        visible,
        "Edições com alto risco de erro",
        "Esta lista inclui edições da Wikipédia em português com Revert Risk "
        f"superior a {WIKI_HIGH_RISK_THRESHOLD:.0%} ou classificadas como positivas pelo CoPE-B, após a triagem de alterações rotineiras.",
        review_panel=True,
    )


def _high_risk_summary_updated_at(counts, now=None):
    """Keep the timestamp stable until a bucket count changes."""
    if now is None:
        now = time.time()
    snapshot = {key: int(counts.get(key, 0)) for key in ("amarelo", "laranja", "vermelho")}
    with HIGH_RISK_SUMMARY_STATE_LOCK:
        state = load_json(HIGH_RISK_SUMMARY_STATE_FILE, {})
        if not isinstance(state, dict) or state.get("counts") != snapshot or not state.get("atualizado"):
            updated = datetime.fromtimestamp(float(now), timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")
            atomic_write_json(HIGH_RISK_SUMMARY_STATE_FILE, {"counts": snapshot, "atualizado": updated})
            return updated
        return str(state["atualizado"])


def count_high_risk_pending(records):
    """Conta todos os cards elegíveis ainda pendentes nas faixas do Selet."""
    counts = {"amarelo": 0, "laranja": 0, "vermelho": 0}
    for record in records:
        if high_risk_action(record)[0] is not None:
            continue
        risk = record.get("revert_risk")
        shown_percent = round((risk or 0) * 100)
        # O CoPE-B pode qualificar um card com risco baixo ou sem pontuação.
        bucket = "vermelho" if shown_percent >= 95 else "laranja" if shown_percent >= 90 else "amarelo"
        counts[bucket] += 1
    return counts


def build_high_risk_summary_wikitext(counts):
    """JSON consumido pelo Selet e pelo painel."""
    payload = {**counts, "atualizado": _high_risk_summary_updated_at(counts)}
    return json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + "\n"


def queue_published_high_risk_summary():
    with WIKI_WRITE_LOCK:
        counts = load_json(WIKI_WRITE_QUEUE_FILE, {}).get("published_main_counts")
        if counts is None:
            return False
        return queue_high_risk_wiki_edit(
            WIKI_HIGH_RISK_SUMMARY_TITLE,
            build_high_risk_summary_wikitext(counts),
            "Sincronizando o resumo com a lista de alto risco publicada",
        )


def build_high_risk_daily_wikitext(day, records):
    return build_high_risk_page(
        records,
        f"Edições com alto risco de erro — {day}",
        f"Arquivo permanente das edições detectadas em {day} (UTC).",
        include_dynamic_learning=False,
    )


HIGH_RISK_MONTH_NAMES = (
    "", "janeiro", "fevereiro", "março", "abril", "maio", "junho",
    "julho", "agosto", "setembro", "outubro", "novembro", "dezembro",
)
HIGH_RISK_MONTH_ABBREVIATIONS = (
    "", "jan", "fev", "mar", "abr", "mai", "jun",
    "jul", "ago", "set", "out", "nov", "dez",
)


def high_risk_archive_days(records):
    days = {
        str(item.get("archive_date"))
        for item in records
        if re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", str(item.get("archive_date") or ""))
    }
    # Keep today's UTC archive available even before its first approved card.
    days.add(datetime.now(timezone.utc).strftime("%Y-%m-%d"))
    return sorted(days)


def high_risk_archive_day_from_title(title):
    if not isinstance(title, str) or not title.startswith(WIKI_HIGH_RISK_ARCHIVE_PREFIX):
        return None
    day = title[len(WIKI_HIGH_RISK_ARCHIVE_PREFIX):]
    try:
        if datetime.strptime(day, "%Y-%m-%d").strftime("%Y-%m-%d") == day:
            return day
    except ValueError:
        pass
    return None


def remember_high_risk_archive_existence(state, title, exists):
    day = high_risk_archive_day_from_title(title)
    if day is None:
        return
    confirmed = set(state.get("confirmed_high_risk_archive_days") or [])
    if exists:
        confirmed.add(day)
    else:
        confirmed.discard(day)
    state["confirmed_high_risk_archive_days"] = sorted(confirmed)


def high_risk_archive_created_days():
    """Track existence separately from whether the last published text is current."""
    state = load_json(WIKI_WRITE_QUEUE_FILE, {})
    if not isinstance(state, dict):
        return set()
    # Legacy queue files already have successful publications recorded as hashes.
    published = state.get("published_hashes") or {}
    created = set(state.get("confirmed_high_risk_archive_days") or [])
    created.update(day for title in published if (day := high_risk_archive_day_from_title(title)))
    return created


def high_risk_archive_day_background(day, records, created_days):
    """Color a day by its most severe unresolved archived card."""
    if day not in created_days:
        return "#eaecf0"  # Gray: daily archive not yet confirmed as created.
    day_records = [record for record in records if record.get("archive_date") == day]
    if not day_records:
        return "#eaecf0"
    pending = [record for record in day_records if high_risk_action(record)[0] is None]
    if not pending:
        return "#d8ecff"  # Blue: every archived card has a recorded outcome.
    risks = []
    for record in pending:
        try:
            risks.append(float(record.get("revert_risk") or 0))
        except (TypeError, ValueError, OverflowError):
            continue
    highest = max(risks, default=0.0)
    if highest >= 0.95:
        return "#f8d7da"  # Red: at least one pending card is red.
    if highest >= 0.90:
        return "#ffd8a8"  # Orange: highest pending card is orange.
    return "#fff3cd"  # Yellow: highest pending card is yellow.


def build_high_risk_header_wikitext(records):
    days = high_risk_archive_days(records)
    available = set(days)
    months = sorted({day[:7] for day in days})
    years = sorted({day[:4] for day in days}, reverse=True)
    created_days = high_risk_archive_created_days()

    # Sete datas mais recentes com arquivo, em ordem crescente da esquerda para a direita.
    recent_days = sorted(days, reverse=True)[:7]
    recent_days.sort()

    lines = [
        "__NOINDEX__",
        '<div style="border:1px solid #a2a9b1; background:#f8f9fa; padding:0.6em; margin-bottom:0.8em">',
        "'''Navegação:''' "
        f"[[{WIKI_HIGH_RISK_TITLE}|avisos pendentes]] · "
        f"[[{WIKI_HIGH_RISK_ARCHIVE_INDEX_TITLE}|arquivo por data]]",
    ]
    history_url = card_history_public_url()
    if history_url:
        lines[-1] += f" · [{history_url} Ocultações pendentes]"
    for year in years:
        links = []
        for month in range(1, 13):
            key = f"{year}-{month:02d}"
            label = HIGH_RISK_MONTH_ABBREVIATIONS[month]
            links.append(
                f"[[{WIKI_HIGH_RISK_ARCHIVE_INDEX_TITLE}#"
                f"{HIGH_RISK_MONTH_NAMES[month].capitalize()}_{year}|{label}]]"
                if key in months else label
            )
        lines.append(f"<small>'''{year}:''' " + " · ".join(links) + "</small>")
    if not years:
        lines.append("<small>''Ainda não há arquivos diários.''</small>")

    if recent_days:
        lines.append('<div style="text-align:center; margin-top:0.45em; line-height:1">')
        lines.append('<span style="display:inline-flex; align-items:stretch; justify-content:center; gap:0">')
        for day in recent_days:
            day_bg = high_risk_archive_day_background(day, records, created_days)
            try:
                day_label = datetime.strptime(day, "%Y-%m-%d").strftime("%d/%m")
            except ValueError:
                day_label = day
            lines.append(
                f'<span style="display:inline-block; min-width:4.6em; padding:0.30em 0.55em; '
                f'box-sizing:border-box; border:1px solid #a2a9b1; margin-left:-1px; '
                f'background:{day_bg}; text-align:center; white-space:nowrap">'
                f"[[{WIKI_HIGH_RISK_ARCHIVE_PREFIX}{day}|'''{day_label}''']]</span>"
            )
        lines.append("</span>")
        lines.append(
            '<div style="margin-top:0.32em; text-align:center; color:#54595d; line-height:1.2">'
            "<small>Ajude a azular as caixas resolvendo as pendências</small></div>"
        )
        lines.append("</div>")

    lines.append("</div>")
    lines.append("{{Usuário:TelesGramBot/Edições de alto risco/Instruções}}")
    lines.append('<div style="clear:both"></div>')
    lines.append("<noinclude>Cabeçalho automático dos avisos e arquivos do TelesGramBot.</noinclude>")
    return "\n".join(lines) + "\n"


def build_high_risk_archive_index_wikitext(records):
    created_days = high_risk_archive_created_days()
    days = set(high_risk_archive_days(records)) | created_days
    months = sorted({day[:7] for day in days}, reverse=True)
    lines = [
        "__NOINDEX__",
        high_risk_header_transclusion(),
        "= Arquivo de edições de alto risco =",
        "Cinza: arquivo diário ainda não criado ou sem cards. Amarelo, laranja e vermelho: maior faixa de risco entre os cards pendentes do dia. Azul: todos os cards do dia foram resolvidos. As semanas começam na segunda-feira.",
    ]
    if not months:
        lines.append("''Ainda não há arquivos diários.''")
        return "\n\n".join(lines) + "\n"

    month_calendar = calendar.Calendar(firstweekday=0)
    for key in months:
        year, month = (int(part) for part in key.split("-"))
        lines.extend([
            f"== {HIGH_RISK_MONTH_NAMES[month].capitalize()} {year} ==",
            '{| class="wikitable" style="text-align:center; width:100%; max-width:42em"',
            "! Seg !! Ter !! Qua !! Qui !! Sex !! Sáb !! Dom",
        ])
        for week in month_calendar.monthdayscalendar(year, month):
            cells = []
            for day_number in week:
                if not day_number:
                    cells.append("")
                    continue
                day = f"{year:04d}-{month:02d}-{day_number:02d}"
                day_bg = high_risk_archive_day_background(day, records, created_days)
                if day in created_days:
                    cells.append(
                        f'style="background:{day_bg}" | '
                        + f"[[{WIKI_HIGH_RISK_ARCHIVE_PREFIX}{day}|'''{day_number}''']]"
                    )
                else:
                    cells.append(f'style="background:#eaecf0" | {day_number}')
            lines.extend(["|-", "| " + " || ".join(cells)])
        lines.append("|}")
    return "\n".join(lines) + "\n"




def high_risk_wiki_title_is_allowed(title):
    return wiki_high_risk_title_is_allowed(title)


def queue_high_risk_wiki_edit(
    title,
    text,
    summary,
    priority=False,
    publication_revision_ids=None,
):
    """Compatibility wrapper: high-risk writes now use the single ptwiki queue."""
    if not high_risk_wiki_title_is_allowed(title):
        raise PermissionError("Título não autorizado na lista de alto risco da ptwiki")
    if not high_risk_publish_enabled():
        return False
    return queue_wiki_edit(
        title,
        text,
        summary,
        write_class="high_risk",
        priority=priority,
        publication_revision_ids=publication_revision_ids,
    )


def high_risk_manual_user_authorized(username, groups=None):
    """Autoriza somente os grupos definidos, validando no servidor."""
    if not str(username or "").strip():
        return False
    return bool(set(groups or ()) & HIGH_RISK_MANUAL_AUTHORIZED_GROUPS)


def ptwiki_groups_for_user(username):
    """Consulta grupos locais da ptwiki para uma identidade já autenticada via OAuth."""
    response = requests.get(
        WIKIPEDIA_API,
        params={
            "action": "query", "format": "json", "formatversion": 2,
            "list": "users", "ususers": username, "usprop": "groups|blockinfo",
        },
        headers=HEADERS, timeout=25,
    )
    response.raise_for_status()
    users = response.json().get("query", {}).get("users", [])
    if not users or users[0].get("missing"):
        return set(), True
    user = users[0]
    blocked = bool(user.get("blockedby") or user.get("blockid"))
    return set(user.get("groups") or ()), blocked


def fetch_ptwiki_manual_decisions():
    """Lê decisões da página única de revisões manuais.

    Cada clique usa section=new e grava no comentário da edição um marcador
    estruturado. O comentário e o autor são obtidos do histórico da ptwiki,
    evitando confiar no campo reviewer enviado pelo JavaScript.
    """
    params = {
        "action": "query", "format": "json", "formatversion": 2,
        "prop": "revisions", "titles": WIKI_HIGH_RISK_MANUAL_TITLE,
        "rvprop": "ids|timestamp|user|comment", "rvlimit": "max",
        "rvdir": "newer",
    }
    decisions = []
    marker = re.compile(r"TelesGramBot:manual\s+revid=(\d+)\s+action=(vandalism|clean|undo)\b", re.I)
    while True:
        response = requests.get(WIKIPEDIA_API, params=params, headers=HEADERS, timeout=30)
        response.raise_for_status()
        data = response.json()
        if data.get("error"):
            raise RuntimeError("API ptwiki: " + safe_log_text(data.get("error")))
        for page in data.get("query", {}).get("pages", []) or []:
            for rev in page.get("revisions", []) or []:
                match = marker.search(str(rev.get("comment") or ""))
                if not match:
                    continue
                decisions.append({
                    "revision_id": int(match.group(1)),
                    "action": match.group(2).lower(),
                    "actor": str(rev.get("user") or ""),
                    "decision_revision_id": int(rev.get("revid") or 0),
                    "timestamp": rev.get("timestamp"),
                })
        cont = data.get("continue")
        if not cont:
            break
        params.update(cont)
    return decisions

def apply_high_risk_manual_decision(decision, *, refresh=True, skip_unchanged=False):
    revision_id = str(int(decision["revision_id"]))
    actor = str(decision.get("actor") or "")
    decision_revid = int(decision.get("decision_revision_id") or 0)
    with high_risk_archive_lock:
        archived = high_risk_archive.get(revision_id)
        if (
            not isinstance(archived, dict)
            or archived.get("ptwiki_delay_verified") is not True
            or decision_revid <= max(
            int(archived.get("manual_decision_revid") or 0), int(archived.get("manual_seen_revid") or 0)
            )
        ):
            return False
    if not high_risk_manual_user_authorized(actor, decision.get("groups")):
        with high_risk_archive_lock:
            if isinstance(high_risk_archive.get(revision_id), dict):
                high_risk_archive[revision_id]["manual_seen_revid"] = decision_revid
        save_high_risk_archive()
        print(f"⚠️ Revisão manual ignorada: {actor} sem grupo autorizado (revid {revision_id}).")
        return False
    action = decision["action"]
    reviewed_at = decision.get("timestamp") or datetime.now(timezone.utc).isoformat()
    with high_risk_archive_lock:
        record = high_risk_archive.get(revision_id)
        if not isinstance(record, dict) or record.get("ptwiki_delay_verified") is not True:
            return False
        if decision_revid <= max(
            int(record.get("manual_decision_revid") or 0),
            int(record.get("manual_seen_revid") or 0),
        ):
            return False
        current_status = record.get("status")
        changed_status = False
        new_status = current_status
        if action == "undo" and current_status == "manual_clean" and record.get("false_positive_at"):
            return False  # Desmarcar o falso positivo primeiro pelo Telegram.
        if action in ("vandalism", "clean") and high_risk_action(record)[0] is None:
            new_status = "manual_vandalism" if action == "vandalism" else "manual_clean"
            changed_status = True
        elif action == "undo" and (
            current_status in ("manual_vandalism", "manual_clean")
            or (current_status == "false_positive" and record.get("manual_reviewer") and "manual_previous_status" in record)
        ):
            new_status = record.get("manual_previous_status")
            changed_status = True
        if action in ("vandalism", "clean") and changed_status:
            record["manual_previous_status"] = current_status
            record["status"] = new_status
            record["manual_reviewer"] = actor
            record["manual_reviewed_at"] = reviewed_at
        elif action == "undo" and changed_status:
            record["status"] = new_status
            record["manual_reviewer"] = None
            record["manual_reviewed_at"] = None
            if current_status == "false_positive":
                record.pop("false_positive_at", None)
                record.pop("false_positive_by", None)
                record.pop("manual_previous_status", None)
        if skip_unchanged and not changed_status:
            return False
        if changed_status:
            record["manual_publication_at"] = reviewed_at
        record["manual_decision_revid"] = decision_revid
        record["manual_seen_revid"] = decision_revid
    save_high_risk_archive()
    with posted_edits_lock:
        live = posted_edits.get(revision_id)
        if isinstance(live, dict):
            if action in ("vandalism", "clean") and changed_status:
                live["manual_previous_status"] = current_status
                live["status"] = new_status
                live["manual_reviewer"] = actor
                live["manual_reviewed_at"] = reviewed_at
                # A decisão na própria Wiki encerra a pendência: não é
                # necessário clicar em Resolver no Telegram. Mantemos o
                # status manual para preservar a classificação válida/incorreta.
                live["resolved_at"] = time.time()
                live["resolved_by"] = actor
                live["resolution"] = "wiki_manual_review_no_action_required"
                live["reply_markup"] = reply_markup_without_resolution_buttons(
                    live.get("reply_markup"), int(revision_id)
                )
            elif action == "undo" and changed_status:
                live["status"] = new_status
                live["manual_reviewer"] = None
                live["manual_reviewed_at"] = None
                live["resolved_at"] = None
                live["resolved_by"] = None
                live.pop("resolution", None)
            live["manual_decision_revid"] = decision_revid
    if isinstance(live, dict) or not skip_unchanged:
        save_posted_edits()

    if action in ("vandalism", "clean") and changed_status:
        resolved_ts = time.time()
        try:
            with posted_edits_lock:
                resolved_record = dict(posted_edits.get(revision_id) or {})
            if resolved_record.get("resolved_at"):
                resolved_ts = float(resolved_record["resolved_at"])
            mark_detection_stat_resolved_no_action(int(revision_id), resolved_ts)
            record_community_event(
                "resolved_no_action",
                actor=actor,
                title=resolved_record.get("title") or archived.get("title"),
                timestamp=resolved_ts,
                revision_id=int(revision_id),
                latency=max(0, resolved_ts - float(resolved_record.get("posted_at", resolved_ts))),
                metadata={
                    "resolution": "wiki_manual_review",
                    "manual_classification": action,
                    "decision_revision_id": decision_revid,
                },
            )
        except Exception as exc:
            print("⚠️ Falha ao registrar resolução automática da revisão Wiki:", safe_exception(exc))

    print(f"✅ Revisão manual processada: revid {revision_id} · {action} · {actor}")
    if changed_status and refresh:
        queue_high_risk_manual_refresh(revision_id)
        update_manual_review_telegram(revision_id)
    return changed_status


def manual_review_telegram_text(record):
    status = record.get("status")
    reviewer = html.escape(str(record.get("manual_reviewer") or ""))
    base = message_with_status(record, "pending") or record.get("base_message", "").rstrip()
    if status == "manual_vandalism":
        return base + " — 🚨 <b>Resolvido manualmente: edição indevida</b> — Revisor: " + reviewer
    if status == "manual_clean":
        return base + " — ✅ <b>Resolvido manualmente: edição legítima</b> — Revisor: " + reviewer
    return base


def update_manual_review_telegram(revision_id):
    revision_id = str(int(revision_id))
    with posted_edits_lock:
        live = posted_edits.get(revision_id)
        if not isinstance(live, dict) or not live.get("message_id"):
            return False
        current = dict(live)
    status = current.get("status")
    if status in ("manual_vandalism", "manual_clean"):
        text = manual_review_telegram_text(current)
        markup = tracked_edit_reply_markup(int(revision_id), current.get("alert_kind", "normal"), include_resolution_buttons=False)
    else:
        text = current.get("base_message", "").rstrip()
        markup = current.get("reply_markup") or tracked_edit_reply_markup(int(revision_id), current.get("alert_kind", "normal"), include_resolution_buttons=True)
    success = edit_telegram_message(current["message_id"], text, parse_mode="HTML", reply_markup=markup)
    if not success:
        print("⚠️ Revisão manual persistida, mas o post do Telegram não pôde ser atualizado:", revision_id)
    return success

def queue_high_risk_manual_refresh(revision_id):
    return queue_high_risk_manual_refreshes([revision_id])


def queue_high_risk_manual_refreshes(revision_ids):
    """Prioriza a lista principal e cada arquivo diário afetado uma vez."""
    with high_risk_archive_lock:
        records = [
            high_risk_archive.get(str(int(revid))) or {}
            for revid in revision_ids
        ]
        records = [
            record for record in records
            if record.get("ptwiki_delay_verified") is True or record.get("wiki_removed")
        ]
        days = {str(record.get("archive_date") or "") for record in records}
    if not records:
        return False
    archived = ptwiki_publishable_high_risk_records()
    queue_high_risk_wiki_edit(
        WIKI_HIGH_RISK_TITLE,
        build_high_risk_wikitext(),
        "Atualizando revisão manual na lista de alto risco",
        priority=True,
    )
    for day in sorted(days):
        if not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", day):
            continue
        day_records = [x for x in archived if x.get("archive_date") == day]
        queue_high_risk_wiki_edit(
            WIKI_HIGH_RISK_ARCHIVE_PREFIX + day,
            build_high_risk_daily_wikitext(day, day_records),
            "Atualizando revisão manual no arquivo de " + day,
            priority=True,
        )
    return True


def maybe_queue_weekly_manual_review_cleanup(now=None):
    """Limpa semanalmente o conteúdo operacional, preservando o histórico wiki."""
    now_ts = float(now if now is not None else time.time())
    state = load_json(HIGH_RISK_MANUAL_CLEANUP_FILE, {})
    if not isinstance(state, dict):
        state = {}
    last = float(state.get("last_cleanup") or 0)
    if last <= 0:
        atomic_write_json(HIGH_RISK_MANUAL_CLEANUP_FILE, {"last_cleanup": now_ts})
        return False
    if now_ts - last < HIGH_RISK_MANUAL_CLEANUP_SECONDS:
        return False
    text = (
        "__NOINDEX__\n"
        "Esta página recebe temporariamente as decisões de revisão manual do TelesGramBot. "
        "Os registros processados são limpos semanalmente; a auditoria permanece disponível no histórico da página.\n"
    )
    queued = queue_high_risk_wiki_edit(
        WIKI_HIGH_RISK_MANUAL_TITLE,
        text,
        "Limpando registros de revisões manuais já processados",
        priority=False,
    )
    if queued:
        atomic_write_json(HIGH_RISK_MANUAL_CLEANUP_FILE, {"last_cleanup": now_ts})
    return queued


def reconcile_high_risk_manual_reviews():
    changed = False
    for decision in fetch_ptwiki_manual_decisions():
        try:
            changed = apply_high_risk_manual_decision(decision) or changed
        except Exception as exc:
            print("⚠️ Revisão manual:", safe_exception(exc))
    return changed


HIGH_RISK_HOURLY_RECONCILE_SECONDS = 3600


def high_risk_daily_reconcile_days(records, now):
    """Include old archives that received a recent manual decision."""
    days = set(high_risk_archive_days(records)[-7:])
    cutoff = now - WIKI_HIGH_RISK_DECISION_RETENTION_SECONDS
    for record in records:
        reviewed_at = parse_mw_timestamp(
            record.get("manual_publication_at") or record.get("manual_reviewed_at")
        )
        day = record.get("archive_date")
        if reviewed_at is not None and reviewed_at >= cutoff and day:
            if high_risk_archive_day_from_title(WIKI_HIGH_RISK_ARCHIVE_PREFIX + str(day)):
                days.add(str(day))
    return sorted(days)


def reconcile_recent_high_risk_daily_pages():
    """Hourly repair of the main page and archives with recent activity.

    Compare the actual wiki content, not only the local published-hash cache.
    This detects missed edits and out-of-band changes without generating no-op edits.
    """
    if not high_risk_publish_enabled() or high_risk_writing_paused():
        return 0
    sync_high_risk_archive()
    normalize_high_risk_archive_dates()
    records = ptwiki_publishable_high_risk_records()
    days = high_risk_daily_reconcile_days(records, time.time())
    main_records = current_high_risk_main_page_records()
    targets = [(
        WIKI_HIGH_RISK_TITLE,
        build_high_risk_wikitext(),
        [int(record["revision_id"]) for record in main_records if record.get("revision_id")],
        "Sincronizando lista principal de edições de alto risco",
    )]
    targets.extend((
        WIKI_HIGH_RISK_ARCHIVE_PREFIX + day,
        build_high_risk_daily_wikitext(
            day, [record for record in records if record.get("archive_date") == day]
        ),
        [int(record["revision_id"]) for record in records
         if record.get("archive_date") == day and record.get("revision_id")],
        "Sincronizando arquivo de " + day,
    ) for day in days)
    queued = 0
    for title, expected, revision_ids, summary in targets:
        try:
            response = requests.get(
                WIKIPEDIA_API,
                params={"action": "query", "format": "json", "formatversion": 2,
                        "prop": "revisions", "titles": title,
                        "rvprop": "content", "rvslots": "main"},
                headers=HEADERS, timeout=25,
            )
            response.raise_for_status()
            data = response.json()
            if data.get("error"):
                raise RuntimeError(str(data["error"]))
            pages = data.get("query", {}).get("pages", [])
            if len(pages) != 1:
                raise RuntimeError("Resposta inesperada da API")
            page = pages[0]
            revisions = page.get("revisions") or []
            current = (revisions[0].get("slots", {}).get("main", {}).get("content")
                       if revisions else None)
            if current is None and not page.get("missing"):
                raise RuntimeError("Conteúdo remoto indisponível")
            if current == expected:
                # Record the remotely verified page even if it was created
                # manually or before the local publication hash was initialized.
                with WIKI_WRITE_LOCK:
                    state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": []})
                    state.setdefault("published_hashes", {})[title] = hashlib.sha256(
                        expected.encode("utf-8")
                    ).hexdigest()
                    remember_high_risk_archive_existence(state, title, exists=True)
                    atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
                mark_high_risk_candidates_published(revision_ids)
                continue
            # Clear stale local hash so a missed publication can be retried.
            with WIKI_WRITE_LOCK:
                state = load_json(WIKI_WRITE_QUEUE_FILE, {"pending": []})
                state.setdefault("published_hashes", {}).pop(title, None)
                remember_high_risk_archive_existence(state, title, exists=current is not None)
                atomic_write_json(WIKI_WRITE_QUEUE_FILE, state)
            if queue_high_risk_wiki_edit(
                title, expected, summary,
                publication_revision_ids=revision_ids,
            ):
                queued += 1
        except Exception as exc:
            print("⚠️ Reconciliação horária da página", title, safe_exception(exc))
    return queued


def queue_high_risk_wiki_pages():
    if not high_risk_publish_enabled():
        return False
    publication_ids = revalidate_approved_high_risk_candidates()
    refresh_pending_high_risk_block_states()
    sync_high_risk_archive()
    normalize_high_risk_archive_dates()
    archived = ptwiki_publishable_high_risk_records()
    queued_any = queue_high_risk_wiki_edit(
        WIKI_HIGH_RISK_TITLE,
        build_high_risk_wikitext(),
        "Atualizando lista de edições de alto risco",
        priority=True,
        publication_revision_ids=publication_ids,
    )
    # Recupera uma atualização do resumo que tenha ficado por enfileirar.
    queued_any = queue_published_high_risk_summary() or queued_any
    # Priority inserts at the head. Enqueue in reverse dependency order so a
    # first deployment creates the template and header before the main page.
    queued_any = queue_high_risk_wiki_edit(
        WIKI_HIGH_RISK_HEADER_TITLE,
        build_high_risk_header_wikitext(archived),
        "Atualizando cabeçalho",
        priority=True,
    ) or queued_any
    queued_any = queue_high_risk_wiki_edit(
        WIKI_HIGH_RISK_ENTRY_TEMPLATE_TITLE,
        build_high_risk_entry_template_wikitext(),
        "Atualizando estrutura dos cartões de alto risco",
        priority=True,
    ) or queued_any
    # Arquivos históricos não são reescritos por mudanças globais da aprendizagem.
    # A sincronização periódica toca apenas o arquivo do dia atual. Arquivos antigos
    # continuam sendo atualizados de forma direcionada quando uma edição daquele dia
    # realmente muda de estado (por exemplo, revisão manual).
    for current_day in high_risk_archive_days(archived)[-7:]:
        day_records = [x for x in archived if x.get("archive_date") == current_day]
        queued_any = queue_high_risk_wiki_edit(
            WIKI_HIGH_RISK_ARCHIVE_PREFIX + current_day,
            build_high_risk_daily_wikitext(current_day, day_records),
            "Atualizando arquivo de " + current_day,
            publication_revision_ids=[
                int(item["revision_id"]) for item in day_records
                if item.get("revision_id")
            ],
        ) or queued_any
    queued_any = queue_high_risk_wiki_edit(
        WIKI_HIGH_RISK_ARCHIVE_INDEX_TITLE,
        build_high_risk_archive_index_wikitext(archived),
        "Atualizando índice do arquivo",
    ) or queued_any
    return queued_any


def high_risk_writing_paused():
    """Independent persistent switch for the ptwiki high-risk pages."""
    try:
        with open(HIGH_RISK_WRITE_CONTROL_FILE, "r", encoding="utf-8") as control:
            state = json.load(control)
        return not isinstance(state, dict) or not isinstance(state.get("paused"), bool) or state["paused"]
    except FileNotFoundError:
        return False
    except Exception as exc:
        print("⚠️ Controle da lista de alto risco da ptwiki indisponível:", safe_exception(exc))
        return True


def set_high_risk_writing_paused(paused):
    with HIGH_RISK_WRITE_LOCK:
        atomic_write_json(HIGH_RISK_WRITE_CONTROL_FILE, {"paused": bool(paused)})


# Compatibilidade com os nomes dos comandos da implantação anterior.
testwiki_writing_paused = high_risk_writing_paused
set_testwiki_writing_paused = set_high_risk_writing_paused


def purge_high_risk_main_page():
    """Invalida o cache da página principal; falha de purge não invalida a edição já publicada."""
    try:
        response = wikimedia_session.post(
            WIKIPEDIA_API,
            data={
                "action": "purge",
                "format": "json",
                "formatversion": 2,
                "titles": WIKI_HIGH_RISK_TITLE,
                "forcelinkupdate": 1,
                "maxlag": 5,
            },
            timeout=25,
        )
        response.raise_for_status()
        data = response.json()
        pages = data.get("purge") or []
        confirmed = any(
            isinstance(page, dict)
            and page.get("title") == WIKI_HIGH_RISK_TITLE
            and ("purged" in page or page.get("purged") is True)
            for page in pages
        )
        if confirmed:
            print("♻️ Purge confirmado:", WIKI_HIGH_RISK_TITLE)
            return True
        print("⚠️ Purge da página principal não confirmado:", safe_log_text(data))
    except Exception as exc:
        print("⚠️ Falha não crítica no purge da página principal:", safe_exception(exc))
    return False


def testwiki_write_once():
    """Legacy entry point intentionally disabled; all writes use the ptwiki queue."""
    return False


def ptwiki_high_risk_worker():
    last_manual_review_check = 0.0
    last_archive_reconcile = 0.0
    restored_removals = False
    visibility_cursor = 0
    while True:
        try:
            if time.time() - last_manual_review_check >= HIGH_RISK_MANUAL_REVIEW_INTERVAL_SECONDS:
                # 3.0: decisões chegam pelo backend OAuth; a página wiki não é mais a fila.
                maybe_queue_weekly_manual_review_cleanup()
                last_manual_review_check = time.time()
            process_due_high_risk_candidates()
            queue_high_risk_wiki_pages()
            if high_risk_publish_enabled() and not high_risk_writing_paused():
                records = sorted(
                    (record for record in ptwiki_publishable_high_risk_records()
                     if record.get("revision_id") and not record.get("wiki_removed")),
                    key=lambda record: int(record["revision_id"]),
                )
                batch = [record for record in records if int(record["revision_id"]) > visibility_cursor][:50]
                if not batch:
                    batch = records[:50]
                if batch:
                    queue_high_risk_visibility_updates(batch)
                    visibility_cursor = int(batch[-1]["revision_id"])
            if not restored_removals and high_risk_publish_enabled() and not high_risk_writing_paused():
                with high_risk_archive_lock:
                    removed = [
                        revid for revid, record in high_risk_archive.items()
                        if record.get("wiki_removed")
                    ]
                queue_high_risk_manual_refreshes(removed)
                restored_removals = True
            if time.time() - last_archive_reconcile >= HIGH_RISK_HOURLY_RECONCILE_SECONDS:
                # Retry on next loop if the scan itself fails.
                reconcile_recent_high_risk_daily_pages()
                last_archive_reconcile = time.time()
        except Exception as exc:
            print("⚠️ Lista de alto risco da ptwiki:", safe_exception(exc))
        time.sleep(30)


# Compatibilidade com supervisores ou imports da versão anterior.
testwiki_high_risk_worker = ptwiki_high_risk_worker


def _load_oauth_states():
    data = load_json(MANUAL_REVIEW_STATE_FILE, {})
    return data if isinstance(data, dict) else {}


def _save_oauth_states(data):
    atomic_write_json(MANUAL_REVIEW_STATE_FILE, data)


def _safe_return_url(value):
    try:
        parsed = urlparse(str(value or ""))
        if parsed.scheme == "https" and parsed.hostname in MANUAL_REVIEW_ALLOWED_RETURN_HOSTS:
            return value
    except Exception:
        pass
    return "https://pt.wikipedia.org/wiki/Usu%C3%A1rio:TelesGramBot/Edi%C3%A7%C3%B5es_de_alto_risco"


def _new_oauth_state(revid, action, return_to, *, reviews=None):
    token = secrets.token_urlsafe(32)
    now = time.time()
    with manual_review_state_lock:
        states = _load_oauth_states()
        states = {k:v for k,v in states.items() if now - float(v.get("created_at", 0)) < MANUAL_REVIEW_STATE_TTL}
        item = {"action": action, "return_to": _safe_return_url(return_to), "created_at": now}
        if reviews is None:
            item["revid"] = int(revid)
        else:
            item["reviews"] = reviews
        states[token] = item
        _save_oauth_states(states)
    return token


def _consume_oauth_state(token):
    now = time.time()
    with manual_review_state_lock:
        states = _load_oauth_states()
        item = states.pop(str(token or ""), None)
        states = {k:v for k,v in states.items() if now - float(v.get("created_at", 0)) < MANUAL_REVIEW_STATE_TTL}
        _save_oauth_states(states)
    if not item or now - float(item.get("created_at", 0)) >= MANUAL_REVIEW_STATE_TTL:
        return None
    return item


def _new_confirm_state(state_item, username, groups):
    token = secrets.token_urlsafe(32)
    now = time.time()
    with manual_review_state_lock:
        states = _load_oauth_states()
        states[token] = {
            "stage": "confirm", "revid": int(state_item["revid"]),
            "action": str(state_item["action"]), "return_to": _safe_return_url(state_item.get("return_to")),
            "username": str(username), "groups": sorted(groups), "created_at": now,
        }
        _save_oauth_states(states)
    return token


def _verified_oauth_reviewer(profile):
    """Valida a identidade devolvida pelo OAuth e consulta os grupos locais na ptwiki."""
    username = str((profile or {}).get("username") or "").strip()
    if not username or (profile or {}).get("blocked"):
        raise PermissionError("Conta Wikimedia inválida ou bloqueada")
    groups, blocked = ptwiki_groups_for_user(username)
    if blocked:
        raise PermissionError("Conta bloqueada na Wikipédia em português")
    if not high_risk_manual_user_authorized(username, groups):
        raise PermissionError("Conta sem grupo autorizado na Wikipédia em português")
    return username, groups


def _oauth_exchange(code):
    response = requests.post(OAUTH_TOKEN_URL, data={
        "grant_type": "authorization_code", "code": code,
        "client_id": OAUTH_CLIENT_ID, "client_secret": OAUTH_CLIENT_SECRET,
        "redirect_uri": OAUTH_REDIRECT_URI,
    }, headers=HEADERS, timeout=30)
    response.raise_for_status()
    data = response.json()
    token = data.get("access_token")
    if not token:
        raise RuntimeError("OAuth não retornou access_token")
    profile = requests.get(OAUTH_PROFILE_URL, headers={**HEADERS, "Authorization": "Bearer " + token}, timeout=30)
    profile.raise_for_status()
    return profile.json()


def apply_wiki_false_positive(revid, actor):
    """Marca pela Wiki usando a mesma base /falsospositivos do botão do Telegram."""
    revision_id = int(revid)
    key = str(revision_id)

    record, availability = get_high_risk_false_positive_record(revision_id, allow_wiki_only=True)
    if availability == "expired":
        raise HighRiskFalsePositiveExpired(
            "O prazo de 7 dias para marcar este falso positivo expirou"
        )
    if availability != "available" or not record:
        raise RuntimeError("Não encontrei os dados deste alerta de alto risco")

    with high_risk_archive_lock, posted_edits_lock:
        archived = high_risk_archive.get(key)
        if not isinstance(archived, dict) or archived.get("wiki_removed"):
            raise RuntimeError("Alerta indisponível; tente novamente")
        live = posted_edits.get(key)
        sources = (archived,) if live is None else (archived, live)
        for source in sources:
            if source.get("alert_kind", "normal") != "normal":
                raise RuntimeError("Falso positivo só pode ser marcado em alertas do detector")
            if source.get("false_positive_at") or source.get("status") == "false_positive":
                raise RuntimeError("Este alerta já está marcado como falso positivo")
            if source.get("status") not in (None, "pending", "manual_clean", "verification_inconclusive"):
                raise RuntimeError("Este alerta já foi resolvido")

        marked_at = time.time()
        record = {**archived, **(live or {})}
        record["diff_url"] = record.get("diff_url") or (
            f"https://pt.wikipedia.org/w/index.php?diff={revision_id}"
        )
        if live is not None:
            record["reply_markup"] = reply_markup_without_resolution_buttons(
                live.get("reply_markup"), revision_id
            )
        fp_item = register_false_positive(record, actor)
        if live is not None:
            live["reply_markup"] = record["reply_markup"]
        for source in sources:
            if source.get("status") != "manual_clean":
                source["status"] = "false_positive"
            source["false_positive_at"] = marked_at
            source["false_positive_by"] = actor

    save_high_risk_archive()
    if live is not None:
        save_posted_edits()
    remove_detection_stat(revision_id)

    if not record.get("message_id"):
        queue_high_risk_manual_refresh(revision_id)
        print("🏷 Falso positivo registrado pela Wiki:", revision_id, "| por:", actor)
        return True

    success = edit_telegram_message(
        record.get("message_id"),
        false_positive_message(fp_item, fixed=False),
        parse_mode="HTML",
        reply_markup=record.get("reply_markup"),
    )

    send_telegram_message(
        (
            "🏷 <b>Falso positivo encaminhado para verificação.</b>\n"
            f'🆔 <a href="https://pt.wikipedia.org/w/index.php?diff={revision_id}">{revision_id}</a>\n'
            f"👤 Marcado por: {html.escape(str(actor))}"
        ),
        chat_id=TELEGRAM_CHANNEL,
        parse_mode="HTML",
        reply_to_message_id=record.get("message_id"),
        reply_markup={
            "inline_keyboard": [[{
                "text": "↩️ Desmarcar falso positivo",
                "callback_data": f"unfalsepos:{revision_id}",
            }]]
        },
    )

    queue_high_risk_manual_refresh(revision_id)
    print(
        "🏷 Falso positivo registrado pela Wiki:", revision_id,
        "| por:", actor,
        "| mensagem atualizada:", bool(success),
    )
    return True


MANUAL_REVIEW_BATCH_LIMIT = 50
manual_review_batches = {}
manual_review_batches_lock = threading.Lock()


def parse_manual_review_batch(raw):
    items = json.loads(raw) if isinstance(raw, str) else raw
    if not isinstance(items, dict) or not 1 <= len(items) <= MANUAL_REVIEW_BATCH_LIMIT:
        raise ValueError("Quantidade de avaliações inválida")
    reviews = {}
    for revid, action in items.items():
        if not isinstance(revid, str) or not re.fullmatch(r"[1-9][0-9]{0,15}", revid):
            raise ValueError("Revisão inválida")
        if action not in ("clean", "vandalism"):
            raise ValueError("Ação inválida para envio em lote")
        reviews[revid] = action
    return reviews


def process_oauth_manual_review_batch(state_item, profile, report_progress):
    username, groups = _verified_oauth_reviewer(profile)
    reviews = parse_manual_review_batch(state_item["reviews"])
    applied = []
    report_progress(0, 0)
    for processed, (revid, action) in enumerate(reviews.items(), start=1):
        with high_risk_archive_lock:
            previous = high_risk_archive.get(revid) or {}
            decision_revid = max(
                int(time.time() * 1000),
                int(previous.get("manual_decision_revid") or 0) + 1,
                int(previous.get("manual_seen_revid") or 0) + 1,
            )
        try:
            changed = apply_high_risk_manual_decision({
                "revision_id": int(revid), "action": action, "actor": username,
                "groups": sorted(groups), "decision_revision_id": decision_revid,
                "timestamp": datetime.now(timezone.utc).isoformat(),
            }, refresh=False, skip_unchanged=True)
            if changed:
                applied.append(revid)
        except Exception as exc:
            print("⚠️ Falha na revisão do lote:", revid, safe_exception(exc))
        report_progress(processed, len(applied))
    return applied


def update_batch_review_publications(revision_ids):
    try:
        queue_high_risk_manual_refreshes(revision_ids)
    except Exception as exc:
        print("⚠️ Falha ao priorizar publicação do lote:", safe_exception(exc))
    for revid in revision_ids:
        try:
            update_manual_review_telegram(revid)
        except Exception as exc:
            print("⚠️ Falha ao atualizar revisão no Telegram:", revid, safe_exception(exc))


def start_manual_review_batch(state, code):
    token = secrets.token_urlsafe(32)
    job = {
        "total": len(state["reviews"]),
        "processed": 0,
        "applied": 0,
        "phase": "auth",
        "started": time.monotonic(),
    }
    with manual_review_batches_lock:
        expired = [
            key for key, item in manual_review_batches.items()
            if item.get("finished", float("inf")) + MANUAL_REVIEW_STATE_TTL < job["started"]
        ]
        for key in expired:
            del manual_review_batches[key]
        manual_review_batches[token] = job

    def report_progress(processed, applied):
        with manual_review_batches_lock:
            job.update(phase="review", processed=processed, applied=applied)

    def run():
        try:
            profile = _oauth_exchange(code)
            applied = process_oauth_manual_review_batch(state, profile, report_progress)
            result = {
                "telesgram_review": "batch", "reviewed": ",".join(applied),
                "skipped": job["total"] - len(applied),
            }
        except PermissionError:
            applied = []
            result = {"telesgram_review": "denied"}
        except Exception as exc:
            print("❌ Processamento do lote:", safe_exception(exc))
            applied = []
            result = {"telesgram_review": "failed"}
        separator = "&" if "?" in state["return_to"] else "?"
        with manual_review_batches_lock:
            job.update(
                redirect=state["return_to"] + separator + urlencode(result),
                finished=time.monotonic(),
            )
        if applied:
            update_batch_review_publications(applied)

    try:
        threading.Thread(target=run, daemon=True).start()
    except RuntimeError:
        with manual_review_batches_lock:
            manual_review_batches.pop(token, None)
        raise
    return token


CARD_HISTORY_LABELS = {
    "waiting": "Aguardando retirada das páginas",
    "scanning": "Verificando histórico",
    "retry": "Consulta interrompida. Nova tentativa agendada",
    "ready": "Pronto para conferência",
    "attention": "Data do arquivo diário indisponível",
    "done": "Encerrado",
}
card_history_wake = threading.Event()
card_history_sessions = {}
card_history_sessions_lock = threading.Lock()


def card_history_public_url():
    callback = urlparse(OAUTH_REDIRECT_URI)
    base = MANUAL_REVIEW_PUBLIC_BASE or (
        f"{callback.scheme}://{callback.netloc}" if callback.netloc else ""
    )
    return base + "/review/ocultacoes" if base.startswith("https://") else ""


def card_history_wiki_notice():
    url = card_history_public_url()
    if not url:
        return ""
    since = time.time() - 10 * 60
    with high_risk_archive_lock:
        recent = any(
            record.get("wiki_removed")
            and record.get("card_history", {}).get("requested_at", 0) >= since
            for record in high_risk_archive.values()
        )
    if recent:
        return f"<small>Retirada de card solicitada. Acompanhe em [{url} Ocultações pendentes].</small>\n"
    return ""


def get_card_history(revid):
    with high_risk_archive_lock:
        record = high_risk_archive.get(str(revid)) or {}
        job = record.get("card_history")
        if job is None:
            return None
        return {**job, "day": record.get("archive_date") or "", "revid": str(revid)}


def update_card_history(revid, expected, **changes):
    with high_risk_archive_lock:
        record = high_risk_archive.get(str(revid))
        if not record:
            return False
        previous = record.get("card_history")
        if expected is not None and get_card_history(revid) != expected:
            return False
        record["card_history"] = {**(previous or {}), **changes}
        try:
            atomic_write_json(HIGH_RISK_ARCHIVE_FILE, high_risk_archive)
        except Exception:
            if previous is None:
                del record["card_history"]
            else:
                record["card_history"] = previous
            raise
    return True


def new_card_history_request():
    now = time.time()
    return {"status": "waiting", "requested_at": now, "next_check": now, "reports": []}


def queue_removed_card_history(revid):
    with high_risk_archive_lock:
        record = high_risk_archive.get(str(revid)) or {}
        if not record.get("wiki_removed"):
            return False
        if "card_history" not in record:
            update_card_history(revid, None, **new_card_history_request())
    card_history_wake.set()
    return True


def card_history_titles(job):
    day = high_risk_archive_day_from_title(WIKI_HIGH_RISK_ARCHIVE_PREFIX + job["day"])
    return [WIKI_HIGH_RISK_TITLE, WIKI_HIGH_RISK_ARCHIVE_PREFIX + day] if day else [WIKI_HIGH_RISK_TITLE]


def check_card_history(job):
    revid = job["revid"]
    titles = card_history_titles(job)
    matcher = high_risk_card_matcher(revid)
    now = time.time()
    try:
        if len(titles) == 1:
            reports = [read_high_risk_card_history(titles[0], matcher)]
            status = "attention" if reports[0]["complete"] else "retry"
            update_card_history(revid, job, status=status, reports=reports, next_check=now + 120)
            return
        heads = [high_risk_history_batch(title, 1)[0] for title in titles]
        if any(head and high_risk_history_presence(head[0], matcher) is not False for head in heads):
            update_card_history(revid, job, status="waiting", next_check=now + 30, reports=[])
            if high_risk_publish_enabled() and not high_risk_writing_paused():
                queue_high_risk_manual_refresh(revid)
            return
        if not update_card_history(revid, job, status="scanning"):
            return
        job = {**job, "status": "scanning"}
        reports = [read_high_risk_card_history(title, matcher) for title in titles]
        complete = all(report["complete"] and report["current"] is False for report in reports)
        if complete and all(card_history_head_still_clean(report, matcher) for report in reports):
            update_card_history(revid, job, status="ready", reports=reports)
        else:
            update_card_history(revid, job, status="retry", reports=reports, next_check=time.time() + 60)
    except Exception as exc:
        print("⚠️ Histórico do card de alto risco:", type(exc).__name__)
        update_card_history(revid, job, status="retry", next_check=time.time() + 120)


def card_history_worker():
    while True:
        try:
            card_history_wake.clear()
            now = time.time()
            with high_risk_archive_lock:
                due = [
                    (job.get("next_check", 0), revid)
                    for revid, record in high_risk_archive.items()
                    if (job := record.get("card_history"))
                    and job["status"] in {"waiting", "scanning", "retry"}
                    and job.get("next_check", 0) <= now
                ]
            if due:
                job = get_card_history(min(due)[1])
                if job and job["status"] in {"waiting", "scanning", "retry"} and job.get("next_check", 0) <= now:
                    check_card_history(job)
                continue
        except Exception as exc:
            print("⚠️ Fila de ocultações:", type(exc).__name__)
        card_history_wake.wait(10)


def new_card_history_session():
    token = secrets.token_urlsafe(32)
    now = time.time()
    with card_history_sessions_lock:
        expired = [key for key, item in card_history_sessions.items() if item["expires"] <= now]
        for key in expired:
            del card_history_sessions[key]
        card_history_sessions[token] = {"csrf": secrets.token_urlsafe(32), "expires": now + 3600}
    return token


def high_risk_card_matcher(revid):
    template = re.escape(WIKI_HIGH_RISK_ENTRY_TEMPLATE_TITLE).replace(r"\ ", "[ _]+")
    return re.compile(r"^\s*\{\{[ \t]*" + template
                      + r"[ \t]*\|\s*revid\s*=\s*" + str(int(revid))
                      + r"\s*(?=\||\}\})", re.MULTILINE)


def high_risk_history_batch(title, limit, continuation=None):
    _, result = wikimedia_api_get({
        "action": "query", "format": "json", "formatversion": 2,
        "prop": "revisions", "titles": title, "rvdir": "older",
        "rvprop": "ids|timestamp|content", "rvslots": "main", "rvlimit": limit,
        **(continuation or {}),
    }, timeout=20, require_auth_when_available=False)
    pages = result.get("query", {}).get("pages", [])
    if result.get("error") or len(pages) != 1 or "invalid" in pages[0]:
        raise RuntimeError("Não foi possível ler o histórico")
    page = pages[0]
    if "missing" in page:
        return [], None
    revisions = page.get("revisions")
    if not revisions:
        raise RuntimeError("Histórico sem revisões acessíveis")
    return revisions, result.get("continue")


def high_risk_history_presence(revision, matcher):
    text = revision.get("slots", {}).get("main", {}).get("content")
    if not isinstance(text, str):
        return None
    return matcher.search(text) is not None


def read_high_risk_card_history(title, matcher):
    report = {"title": title, "matches": [], "unknown": [], "starts": [],
              "complete": False, "head": None, "current": None}
    continuation = None
    previous = None
    while True:
        try:
            revisions, continuation = high_risk_history_batch(title, 50, continuation)
        except Exception as exc:
            print("⚠️ Consulta do histórico de alto risco:", type(exc).__name__)
            return report
        for revision in revisions:
            revision_id = revision["revid"]
            presence = high_risk_history_presence(revision, matcher)
            if report["head"] is None:
                report.update(head=revision_id, current=presence)
            if presence is False and previous is not None:
                report["starts"].append(previous)
            previous = None
            if presence is None:
                report["unknown"].append(revision_id)
            elif presence:
                previous = (revision_id, revision["timestamp"], revision["parentid"])
                report["matches"].append(revision_id)
        if not continuation:
            if previous is not None and previous[2] == 0:
                report["starts"].append(previous)
            if report["head"] is None:
                report["current"] = False
            report["complete"] = True
            break
    return report


def card_history_head_still_clean(report, matcher):
    revisions, continuation = high_risk_history_batch(report["title"], 50)
    for revision in revisions:
        if high_risk_history_presence(revision, matcher) is not False:
            return False
        if revision["revid"] == report["head"]:
            return True
    return report["head"] is None and not continuation


def high_risk_revision_delete_links(report, page_label):
    ids = [revision for revision in report["matches"] if revision != report["head"]]
    links = []
    for start in range(0, len(ids), 50):
        batch = ids[start:start + 50]
        params = [("type", "revision"), ("title", "Especial:Eliminar_edição")]
        params.extend((f"ids[{revision}]", "1") for revision in batch)
        url = "https://pt.wikipedia.org/w/index.php?" + urlencode(params)
        label = f"Abrir RevisionDelete · {page_label}"
        if len(ids) > 50:
            label += f" ({start + 1}–{start + len(batch)})"
        else:
            label += f" ({len(batch)})"
        links.append(f'<li><a href="{html.escape(url, quote=True)}">{html.escape(label)}</a></li>')
    return "<ul>" + "".join(links) + "</ul>" if links else ""


def confirmed_card_history_reports(job):
    reports = job.get("reports", [])
    if (
        job["status"] in {"ready", "done"}
        and len(reports) == 2
        and all(report["complete"] and report["current"] is False for report in reports)
    ):
        return reports
    return []


def revision_delete_page_label(report):
    return "Lista principal" if report["title"] == WIKI_HIGH_RISK_TITLE else "Arquivo diário"


def remove_high_risk_wiki_card(revid):
    """Atomically record the exclusion and its pending history lookup."""
    key = str(int(revid))
    # The publication worker uses this lock before preparing and posting a page.
    with WIKI_WRITE_LOCK:
        with high_risk_archive_lock:
            previous = high_risk_archive.get(key) or {}
            removed = previous.get("wiki_removed") is True
            if not removed and previous.get("ptwiki_delay_verified") is not True:
                raise ValueError("Cartão indisponível")
            if not removed or "card_history" not in previous:
                high_risk_archive[key] = {
                    "wiki_removed": True,
                    "archive_date": previous.get("archive_date") or high_risk_record_date(previous),
                    "card_history": new_card_history_request(),
                }
                try:
                    atomic_write_json(HIGH_RISK_ARCHIVE_FILE, high_risk_archive)
                except Exception:
                    high_risk_archive[key] = previous
                    raise
    card_history_wake.set()


def process_oauth_manual_review(state_item, profile):
    username = str(profile.get("username") or "").strip()
    if not username or profile.get("blocked"):
        raise PermissionError("Conta Wikimedia inválida ou bloqueada")
    groups, blocked = ptwiki_groups_for_user(username)
    if blocked or not high_risk_manual_user_authorized(username, groups):
        raise PermissionError("Conta sem grupo autorizado na Wikipédia em português")
    revid = int(state_item["revid"])
    action = str(state_item["action"])
    if action not in ("clean", "vandalism", "falsepos", "undo", "remove"):
        raise ValueError("Ação inválida")
    if action == "remove":
        remove_high_risk_wiki_card(revid)
        return username
    if action == "falsepos":
        apply_wiki_false_positive(revid, username)
        return username
    decision = {
        "revision_id": revid, "action": action, "actor": username,
        "groups": sorted(groups), "decision_revision_id": int(time.time() * 1000),
        "timestamp": datetime.now(timezone.utc).isoformat(),
    }
    # Evita colisão com um clique no mesmo milissegundo.
    with high_risk_archive_lock:
        old = high_risk_archive.get(str(revid)) or {}
        decision["decision_revision_id"] = max(decision["decision_revision_id"], int(old.get("manual_decision_revid") or 0) + 1)
    changed = apply_high_risk_manual_decision(decision)
    if not changed:
        raise RuntimeError("A revisão já possui um desfecho mais recente ou a ação não é aplicável")
    return username


class ManualReviewHTTPHandler(BaseHTTPRequestHandler):
    server_version = "TelesGramBot/3.0"

    def log_message(self, fmt, *args):
        if urlparse(self.path).path not in ("/review/progress", "/review/ocultacoes", "/oauth/callback"):
            print("🌐 Revisão manual:", safe_log_text(fmt % args))

    def _redirect(self, url, *, cookie=None):
        self.send_response(302)
        self.send_header("Location", url)
        if cookie:
            self.send_header("Set-Cookie", cookie)
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def _html(self, status, title, message, *, refresh=False, details=""):
        body = ("<!doctype html><meta charset='utf-8'><meta name='viewport' content='width=device-width'>"
                "<meta name='referrer' content='no-referrer'>"
                + ("<meta http-equiv='refresh' content='2'>" if refresh else "")
                + "<title>" + html.escape(title) + "</title><body style='font-family:system-ui;padding:2rem'>"
                "<h2>" + html.escape(title) + "</h2><p>" + html.escape(message) + "</p>" + details + "</body>").encode()
        self.send_response(status); self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body))); self.send_header("Cache-Control", "no-store")
        self.end_headers(); self.wfile.write(body)

    def _card_history_session(self):
        try:
            cookies = SimpleCookie(self.headers.get("Cookie", ""))
            token = cookies.get("telesgram_ocultacoes")
        except CookieError:
            return None
        with card_history_sessions_lock:
            session = card_history_sessions.get(token.value) if token else None
            if session and session["expires"] > time.time():
                return session
        return None

    def _card_history_login(self, revid):
        state = _new_oauth_state(revid, "card_history", None)
        return self._redirect(OAUTH_AUTHORIZE_URL + "?" + urlencode({
            "client_id": OAUTH_CLIENT_ID,
            "response_type": "code",
            "redirect_uri": OAUTH_REDIRECT_URI,
            "state": state,
        }))

    def _show_card_history_queue(self, session):
        with high_risk_archive_lock:
            jobs = [(revid, record["card_history"]) for revid, record in high_risk_archive.items()
                    if record.get("card_history", {}).get("status") not in (None, "done")]
        jobs.sort(key=lambda item: (item[1]["status"] != "ready", -item[1]["requested_at"]))
        rows = []
        for revid, job in jobs:
            reports = confirmed_card_history_reports(job)
            links = "".join(
                high_risk_revision_delete_links(report, revision_delete_page_label(report))
                for report in reports
            )
            if reports and not links:
                links = "<p>Nenhuma revisão com o card foi identificada.</p>"
            details_url = "/review/ocultacoes?" + urlencode({"revid": revid})
            rows.append(
                f'<li><strong>Edição {html.escape(revid)}</strong> · '
                f'{html.escape(CARD_HISTORY_LABELS[job["status"]])}'
                + links
                + f'<a href="{html.escape(details_url)}">Detalhes</a>'
                + (self._card_history_done_form(session, revid) if reports else "")
                + "</li>"
            )
        form = ('<form method="post" action="/review/ocultacoes">'
                f'<input type="hidden" name="csrf" value="{html.escape(session["csrf"])}">'
                '<label>ID de um card já retirado <input name="revid" inputmode="numeric" '
                'pattern="[1-9][0-9]*" required></label> '
                '<button name="action" value="find">Consultar</button></form>')
        message = "Acompanhe aqui os casos que aguardam conferência." if jobs else "Nenhuma ocultação pendente."
        return self._html(200, "Ocultações pendentes", message,
                          details=("<ul>" + "".join(rows) + "</ul>" if rows else "") + form
                          + f'<p><a href="{html.escape(_safe_return_url(None))}">Voltar à lista de alto risco</a></p>')

    def _card_history_done_form(self, session, revid):
        return ('<form method="post" action="/review/ocultacoes">'
                f'<input type="hidden" name="csrf" value="{html.escape(session["csrf"])}">'
                f'<input type="hidden" name="revid" value="{html.escape(revid)}">'
                '<button name="action" value="done">Dar baixa no caso</button></form>')

    def _show_card_history(self, session, job):
        escape = html.escape
        items = []
        ready = bool(confirmed_card_history_reports(job))
        if ready:
            try:
                matcher = high_risk_card_matcher(job["revid"])
                ready = all(card_history_head_still_clean(report, matcher) for report in job["reports"])
            except Exception:
                ready = False
            if not ready and job["status"] == "ready":
                update_card_history(job["revid"], job, status="retry", next_check=time.time())
                card_history_wake.set()
        for report in job["reports"]:
            count = len(report["matches"])
            items.append(f'<h3>{escape(report["title"])}</h3><p>Revisões com o card identificado: {count}.</p>')
            if ready:
                items.append(high_risk_revision_delete_links(report, revision_delete_page_label(report)))
            if not report["complete"]:
                items.append("<p>Busca parcial. Há revisões anteriores ainda não verificadas.</p>")
            if report["unknown"]:
                ids = ", ".join(map(str, report["unknown"]))
                items.append(f'<details><summary>Revisões com texto indisponível '
                             f'({len(report["unknown"])})</summary><p>{ids}</p></details>')
            for revision, timestamp, parent in reversed(report["starts"]):
                diff = "https://pt.wikipedia.org/w/index.php?" + urlencode({"diff": revision, "oldid": parent or "prev"})
                items.append(f'<p>Inserção em {escape(timestamp)} · <a href="{escape(diff)}">Diferença {revision}</a></p>')
            if report["matches"]:
                ids = ", ".join(map(str, report["matches"]))
                items.append(f"<details><summary>IDs das revisões com o card</summary><p>{ids}</p></details>")
        status = CARD_HISTORY_LABELS[job["status"]]
        if ready and job["status"] == "ready":
            status += ". O formulário da Wikipédia afeta o texto inteiro de cada revisão selecionada."
        elif job["status"] == "ready":
            status = "A verificação das versões atuais será refeita antes de liberar os links."
        if ready and job["status"] == "ready":
            items.append(self._card_history_done_form(session, job["revid"]))
        items.append('<p><a href="/review/ocultacoes">Voltar a Ocultações pendentes</a></p>')
        return self._html(200, "Histórico do card", status, details="".join(items))

    def _card_history_post(self):
        session = self._card_history_session()
        if not session:
            return self._redirect("/review/ocultacoes")
        try:
            length = int(self.headers.get("Content-Length", "0"))
            if not 0 < length <= 4096:
                raise ValueError("Tamanho inválido")
            form = {key: values[0] for key, values in parse_qs(self.rfile.read(length).decode("utf-8")).items()}
        except (ValueError, UnicodeError):
            return self._html(400, "Pedido inválido", "Confira o ID da edição.")
        if form.get("csrf") != session["csrf"]:
            return self._html(403, "Pedido inválido", "Reabra a fila para continuar.")
        revid = form.get("revid", "")
        if not re.fullmatch(r"[1-9][0-9]{0,15}", revid):
            return self._html(400, "ID inválido", "Informe o ID da edição monitorada.")
        if form.get("action") == "find":
            if not queue_removed_card_history(revid):
                return self._html(404, "Card indisponível", "O bot não tem um registro de retirada para esse card.",
                                  details='<p><a href="/review/ocultacoes">Voltar à fila</a></p>')
            return self._redirect("/review/ocultacoes?" + urlencode({"revid": revid}))
        if form.get("action") == "done":
            job = get_card_history(revid)
            if job and job["status"] == "ready":
                update_card_history(revid, job, status="done")
            return self._redirect("/review/ocultacoes")
        return self._html(400, "Pedido inválido", "Volte à fila para continuar.")

    def do_GET(self):
        parsed = urlparse(self.path)
        q = parse_qs(parsed.query)
        if parsed.path == "/health":
            return self._html(200, "TelesGramBot 3.01", "Servidor de revisão manual ativo.")
        if parsed.path in {"/review/card-history", "/review/card-history/find"}:
            return self._redirect("/review/ocultacoes")
        if parsed.path == "/review/ocultacoes":
            revid = (q.get("revid") or ["0"])[0]
            if not re.fullmatch(r"(?:0|[1-9][0-9]{0,15})", revid):
                return self._html(400, "ID inválido", "Informe o ID da edição monitorada.")
            session = self._card_history_session()
            if session is None:
                return self._card_history_login(revid)
            if revid == "0":
                return self._show_card_history_queue(session)
            job = get_card_history(revid)
            if job is None:
                return self._html(404, "Caso indisponível", "Este card não está na fila de ocultações.",
                                  details='<p><a href="/review/ocultacoes">Voltar à fila</a></p>')
            return self._show_card_history(session, job)
        if parsed.path == "/review/progress":
            token = (q.get("id") or [""])[0]
            with manual_review_batches_lock:
                job = dict(manual_review_batches.get(token) or {})
            if not job:
                return self._html(410, "Progresso indisponível",
                                  "Volte à Wikipédia e confira as avaliações registradas.")
            if job.get("redirect"):
                return self._redirect(job["redirect"])
            elapsed = int(time.monotonic() - job["started"])
            if job["phase"] == "auth":
                message = "Verificando a autorização Wikimedia."
            else:
                message = (
                    f'{job["processed"]} de {job["total"]} verificadas. '
                    f'{job["applied"]} registradas.'
                )
            return self._html(200, "Avaliações em andamento", f"{message} Tempo decorrido {elapsed} s.", refresh=True)
        if parsed.path == "/oauth/login":
            return self._html(410, "Fluxo antigo desativado", "Inicie a revisão pelos botões da página de alto risco.")
        if parsed.path == "/oauth/callback":
            state = _consume_oauth_state((q.get("state") or [""])[0])
            if not state:
                return self._html(400, "Sessão expirada", "O pedido OAuth é inválido, expirou ou já foi utilizado.")
            if q.get("error"):
                return self._redirect(state["return_to"] + ("&" if "?" in state["return_to"] else "?") + "telesgram_review=cancelled")
            code = (q.get("code") or [""])[0]
            try:
                if state["action"] == "batch":
                    token = start_manual_review_batch(state, code)
                    return self._redirect("/review/progress?" + urlencode({"id": token}))
                profile = _oauth_exchange(code)
                if state["action"] == "card_history":
                    _verified_oauth_reviewer(profile)
                    token = new_card_history_session()
                    path = "/review/ocultacoes"
                    if state["revid"]:
                        path += "?" + urlencode({"revid": state["revid"]})
                    return self._redirect(path, cookie=f"telesgram_ocultacoes={token}; "
                                          "Path=/review/ocultacoes; Max-Age=3600; Secure; HttpOnly; SameSite=Lax")
                username = process_oauth_manual_review(state, profile)
                result = (
                    {"telesgram_review": "removed", "reviewed": state["revid"]}
                    if state["action"] == "remove"
                    else {"telesgram_review": "ok", "reviewer": username}
                )
                target = urlparse(state["return_to"])
                query = target.query + ("&" if target.query else "") + urlencode(result)
                return self._redirect(target._replace(query=query).geturl())
            except PermissionError as exc:
                return self._html(403, "Revisão não autorizada", str(exc))
            except HighRiskFalsePositiveExpired as exc:
                return self._html(410, "Prazo encerrado", str(exc))
            except Exception as exc:
                print("❌ OAuth/revisão manual:", safe_exception(exc))
                return self._html(500, "Falha na revisão", "A decisão não foi aplicada. Tente novamente.")
        return self._html(404, "Não encontrado", "Endpoint inexistente.")

    def _cors_origin(self):
        origin = str(self.headers.get("Origin") or "")
        return origin if origin == "https://pt.wikipedia.org" else None

    def do_OPTIONS(self):
        if urlparse(self.path).path != "/review/start":
            return self._html(404, "Não encontrado", "Endpoint inexistente.")
        origin = self._cors_origin()
        if not origin:
            return self._html(403, "Origem não autorizada", "Origem não autorizada.")
        self.send_response(204)
        self.send_header("Access-Control-Allow-Origin", origin)
        self.send_header("Vary", "Origin")
        self.send_header("Access-Control-Allow-Methods", "POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def do_POST(self):
        parsed = urlparse(self.path)
        if parsed.path == "/review/ocultacoes":
            return self._card_history_post()
        if parsed.path == "/review/start":
            # POST de navegação normal: evita fetch/CORS entre a ptwiki e o backend.
            origin = str(self.headers.get("Origin") or "")
            if origin and origin != "https://pt.wikipedia.org":
                return self._html(403, "Origem não autorizada", "Origem não autorizada.")
            try:
                length = min(int(self.headers.get("Content-Length", "0")), 4096)
                raw = self.rfile.read(length).decode("utf-8", "replace")
                content_type = str(self.headers.get("Content-Type") or "").lower()
                if "application/json" in content_type:
                    payload = json.loads(raw or "{}")
                else:
                    form = parse_qs(raw)
                    payload = {key: (values[0] if values else "") for key, values in form.items()}
                action = str(payload.get("action") or "")
                if action not in ("clean", "vandalism", "falsepos", "undo", "batch", "remove"):
                    raise ValueError("Ação inválida")
                reviews = parse_manual_review_batch(payload.get("reviews")) if action == "batch" else None
                revid = None if reviews is not None else int(payload.get("revid"))
                if action == "falsepos":
                    record, availability = get_high_risk_false_positive_record(
                        revid, allow_wiki_only=True
                    )
                    if availability == "expired":
                        return self._html(
                            410,
                            "Prazo encerrado",
                            "O prazo de 7 dias para marcar este falso positivo expirou.",
                        )
                    if availability != "available" or not record:
                        return self._html(
                            404,
                            "Alerta não encontrado",
                            "Não encontrei os dados deste alerta de alto risco.",
                        )
                state = _new_oauth_state(revid, action, payload.get("return_to"), reviews=reviews)
                auth_url = OAUTH_AUTHORIZE_URL + "?" + urlencode({
                    "client_id": OAUTH_CLIENT_ID,
                    "response_type": "code",
                    "redirect_uri": OAUTH_REDIRECT_URI,
                    "state": state,
                })
                return self._redirect(auth_url)
            except Exception as exc:
                print("❌ Início de revisão manual:", safe_exception(exc))
                return self._html(400, "Pedido inválido", "Não foi possível iniciar a revisão.")
        if parsed.path != "/review/confirm":
            return self._html(404, "Não encontrado", "Endpoint inexistente.")
        try:
            length = min(int(self.headers.get("Content-Length", "0")), 4096)
            form = parse_qs(self.rfile.read(length).decode("utf-8", "replace"))
            state = _consume_oauth_state((form.get("token") or [""])[0])
            if not state or state.get("stage") != "confirm":
                return self._html(400, "Confirmação expirada", "A confirmação é inválida, expirou ou já foi utilizada.")
            # Revalida o grupo na ptwiki no instante da decisão.
            groups, blocked = ptwiki_groups_for_user(state["username"])
            if blocked or not high_risk_manual_user_authorized(state["username"], groups):
                return self._html(403, "Revisão não autorizada", "A conta não possui mais um grupo autorizado.")
            decision = {
                "revision_id": int(state["revid"]), "action": state["action"], "actor": state["username"],
                "groups": sorted(groups), "decision_revision_id": int(time.time() * 1000),
                "timestamp": datetime.now(timezone.utc).isoformat(),
            }
            with high_risk_archive_lock:
                old = high_risk_archive.get(str(state["revid"])) or {}
                decision["decision_revision_id"] = max(decision["decision_revision_id"], int(old.get("manual_decision_revid") or 0) + 1)
            if not apply_high_risk_manual_decision(decision):
                return self._html(409, "Decisão não aplicada", "A revisão já possui um desfecho mais recente ou esta ação não é aplicável.")
            target = state["return_to"] + ("&" if "?" in state["return_to"] else "?") + urlencode({"telesgram_review":"ok"})
            return self._redirect(target)
        except Exception as exc:
            print("❌ Confirmação de revisão manual:", safe_exception(exc))
            return self._html(500, "Falha na revisão", "A decisão não foi aplicada. Tente novamente.")


def manual_review_http_server():
    try:
        server = ThreadingHTTPServer(("0.0.0.0", MANUAL_REVIEW_HTTP_PORT), ManualReviewHTTPHandler)
        print("🌐 Revisão manual OAuth: servidor HTTP ativo na porta", MANUAL_REVIEW_HTTP_PORT)
        server.serve_forever()
    except Exception as exc:
        print("❌ Servidor OAuth:", safe_exception(exc))

def _supervise_worker(name, target):
    delay = 2
    while True:
        started = time.monotonic()
        try:
            target()
            if name == "copyvio-worker" and (
                not COPYVIO_BRAVE_KEY or COPYVIO_MODE not in {"shadow", "publish"}
            ):
                return
            safe_log(f"Serviço {name} encerrou inesperadamente.")
        except Exception as exc:
            safe_log(f"Serviço {name} falhou: {safe_exception(exc)}")
        if time.monotonic() - started >= 300:
            delay = 2
        safe_log(f"Reiniciando {name} em {delay}s")
        time.sleep(delay)
        delay = min(delay * 2, 300)


def main():
    print("========================================")
    print("Detector de vandalismo ptwiki")
    print(f"Versão {BOT_VERSION} | Build {BOT_BUILD}")
    print("========================================")

    remove_telegram_webhook()
    time.sleep(1)
    check_telegram_webhook()

    storage_ok = ensure_storage()

    if not storage_ok:
        print(
            "⚠️ Persistência pode não funcionar."
        )

    load_watchlist()
    load_temporary_watchlist()
    load_observed_users()
    load_post_block_observations()
    load_ignored_users()
    load_abuse_filters()
    load_abuse_filter_state()
    load_abuse_filter_test_observations()
    # O arquivo de alto risco precisa estar em memória antes de posted_edits:
    # ele define a retenção seletiva de 7 dias e recupera registros antigos.
    load_high_risk_archive()
    load_posted_edits()
    load_detection_stats()
    load_pending_summary_state()
    load_reversible_actions()
    load_community_stats()
    load_false_positives()
    load_false_negatives()

    cleanup_expired_observations()
    activate_due_post_block_observations()
    cleanup_expired_temporary_watches()
    cleanup_expired_ignored_users()
    cleanup_posted_edits()
    cleanup_detection_stats()
    cleanup_community_stats()

    print(
        "🔎 Revert Risk mínimo:",
        f"{REVERT_RISK_THRESHOLD:.0%}"
    )
    print(
        "🚨 Publicação:",
        f"{VANDALISM_THRESHOLD:.0%}"
    )
    print(
        "👶 Idade máxima:",
        MAX_ACCOUNT_AGE_DAYS,
        "dias"
    )
    print(
        "✏️ Máximo de edições:",
        MAX_USER_EDITS
    )
    print("⏳ Observação de conta: 6 horas")
    print("👁 Vigilância temporária de página: 6 horas")
    print("🙈 Ignorar conta: 6 horas")
    print("🔒 Monitor de bloqueios: ativo")
    print("🔎 Observação automática pós-bloqueio: ativa")
    print("🛡️ Monitor de proteção de páginas: ativo")
    print(
        "🛡 Monitor de filtros de abuso: ativo"
    )
    print(
        "🔐 AbuseFilter: usa sessão autenticada Wikimedia quando disponível"
    )
    print(
        "↩️ Monitor de reversões: ativo"
    )
    wikimedia_login()

    print(
        "✅ Monitor de patrulhamento: "
        "sessão autenticada quando configurada"
    )
    print(
        "🔄 Patrulhamento em lote: máximo de "
        "1 chamada a cada 50s"
    )
    print(
        "📊 Relatório diário: 20:05 "
        "(horário de Brasília)"
    )
    print(
        "🗃 Histórico estatístico: 90 dias"
    )
    print(
        "🕒 Resumo prioritário: a cada 2 horas, "
        "top 10 por risco, 48h; alto risco por 7 dias"
    )
    print(
        "🧹 Reconciliação de pendências: a cada 30 minutos, "
        "com confirmação de páginas eliminadas"
    )
    print(
        "📝 Relatórios wiki: escrita habilitada com limite de 60 minutos"
    )
    print(
        "⏳ Alto risco ptwiki:", PTWIKI_HIGH_RISK_MODE,
        "| espera:", WIKI_HIGH_RISK_DELAY_SECONDS // 3600, "horas",
        "| escrita:", "habilitada" if high_risk_publish_enabled() else "desabilitada",
    )
    print(
        "🔒 Prefixo permitido para futura escrita:",
        WIKI_ALLOWED_TITLE_PREFIX
    )

    threads = [
        ("wiki-write", wiki_write_queue_worker),
        ("telegram-sender", telegram_sender),
        ("analysis-worker", analysis_worker),
        ("copyvio-worker", copyvio_worker),
        ("block-worker", block_worker),
        ("post-block-observation", post_block_observation_scheduler),
        ("protection-worker", protection_worker),
        ("page-deletion-worker", page_deletion_worker),
        ("eventstream-watchdog", eventstream_watchdog),
        ("telegram-listener", telegram_command_listener),
        ("abuse-filter-monitor", abuse_filter_monitor),
        ("posted-edit-status", posted_edit_status_monitor),
        ("reversal-result-worker", _reversal_result_worker),
        ("patrol-result-worker", _patrol_result_worker),
        ("posted-status-maintenance", _posted_status_maintenance),
        ("posted-edit-patrol", posted_edit_patrol_monitor),
        ("daily-detection-report", daily_detection_report_scheduler),
        ("pending-alerts-summary", pending_alerts_summary_scheduler),
        ("pending-resolution-reconciliation", pending_resolution_reconciliation_scheduler),
        ("ptwiki-high-risk-delay", ptwiki_high_risk_worker),
        ("visibility-notices", visibility_notice_worker),
        ("pattern-publication", pattern_publication_worker),
        ("card-history", card_history_worker),
        ("manual-review-http", manual_review_http_server),
    ]

    for name, target in threads:
        threading.Thread(
            target=_supervise_worker,
            args=(name, target),
            daemon=True,
            name=name
        ).start()

    time.sleep(2)

    # A indisponibilidade do Telegram não deve impedir a conexão ao
    # EventStreams. O anúncio de versão roda isolado do fluxo principal.
    threading.Thread(
        target=version_announcement_worker,
        daemon=True,
        name="version-announcement",
    ).start()

    wikimedia_loop()


if __name__ == "__main__":
    main()

