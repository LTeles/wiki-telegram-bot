#!/usr/bin/env python3
"""Extract evaluation metadata from the TelesGramBot archive without its text."""
import argparse
import csv
import json
import os
import sys
from pathlib import Path

LABELS = {"manual_vandalism": "1", "manual_clean": "0", "false_positive": "0"}
FIELDS = (
    "revision_id", "human_label", "archive_status", "cope_b_label",
    "cope_b_confidence", "labeler_version_id", "page_creation", "comparison",
)


def read_archive(path):
    with path.open(encoding="utf-8") as source:
        archive = json.load(source)
    if not isinstance(archive, dict):
        raise ValueError("O arquivo deve conter um objeto indexado por revisão.")
    return archive


def reviewed_rows(archive):
    for revision_id, record in archive.items():
        if not revision_id.isascii() or not revision_id.isdecimal() or not isinstance(record, dict):
            continue
        status = record.get("status")
        if not isinstance(status, str) or status not in LABELS:
            continue
        if any(record.get(field) for field in ("wiki_removed", "wiki_hide_preview", "wiki_hide_summary")):
            continue

        cope = record.get("cope_b")
        cope = cope if isinstance(cope, dict) else {}
        predicted = cope.get("label")
        predicted = predicted if predicted in ("0", "1") else ""
        confidence = cope.get("confidence")
        if not predicted or type(confidence) not in (float, int) or not 0.5 <= confidence <= 1:
            confidence = ""
        version = cope.get("labeler_version_id")
        if not predicted or not isinstance(version, str) or not version.replace("-", "").replace("_", "").isalnum():
            version = ""
        human_label = LABELS[status]
        comparison = "sem_triagem_registrada"
        if predicted:
            comparison = "concorda"
            if predicted != human_label:
                comparison = "falso_positivo_cope_b" if predicted == "1" else "falso_negativo_cope_b"

        page_creation = {"True": "sim", "False": "não"}.get(str(record.get("is_new_page")), "")
        yield {
            "revision_id": revision_id,
            "human_label": human_label,
            "archive_status": status,
            "cope_b_label": predicted,
            "cope_b_confidence": confidence,
            "labeler_version_id": version,
            "page_creation": page_creation,
            "comparison": comparison,
        }


def main():
    base = Path(os.environ.get("TOOL_DATA_DIR", "/data"))
    parser = argparse.ArgumentParser(
        description="Exporta decisões humanas e a triagem registrada. Não exporta texto nem credenciais."
    )
    parser.add_argument("--arquivo", type=Path, default=base / "ptwiki_high_risk_archive.json")
    args = parser.parse_args()
    try:
        archive = read_archive(args.arquivo)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"Erro ao ler o arquivo de alto risco: {exc}\n")
    writer = csv.DictWriter(sys.stdout, fieldnames=FIELDS)
    writer.writeheader()
    writer.writerows(reviewed_rows(archive))


if __name__ == "__main__":
    main()
