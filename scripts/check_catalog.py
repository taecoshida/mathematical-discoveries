"""Validate the shape of the public catalog; not a mathematics verifier."""
import argparse
import json
import re
from datetime import date
from pathlib import Path
from urllib.parse import quote

FIELDS = {"id", "title", "kind", "repository", "commit", "path", "state",
          "review", "novelty", "evidence_scope"}
STATES = {"available", "under_review", "superseded", "withdrawn"}
REVIEWS = {"not_established", "specialist_feedback", "peer_reviewed"}
NOVELTY = {"not_established", "known", "candidate", "externally_supported", "disputed", "not_applicable"}
KINDS = {"research_note", "research_tool", "formalization", "correction"}

def source_url(entry):
    return ("https://github.com/" + entry["repository"] + "/blob/" +
            entry["commit"] + "/" + quote(entry["path"], safe="/"))

def validate(doc):
    if not isinstance(doc, dict) or doc.get("schema") != "research-catalog-v1":
        raise ValueError("unexpected catalog schema")
    if not isinstance(doc.get("notice"), str) or not doc["notice"].strip():
        raise ValueError("catalog notice required")
    try:
        date.fromisoformat(doc["snapshot_date"])
    except (KeyError, TypeError, ValueError) as exc:
        raise ValueError("invalid snapshot_date") from exc
    if not isinstance(doc.get("entries"), list):
        raise ValueError("entries must be a list")
    seen = set()
    for entry in doc["entries"]:
        if not isinstance(entry, dict) or set(entry) != FIELDS:
            raise ValueError("entry has missing or unexpected fields")
        if not all(isinstance(v, str) and v.strip() for v in entry.values()):
            raise ValueError("nonempty strings required")
        ident = entry["id"]
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", ident) or ident in seen:
            raise ValueError("invalid or duplicate id: " + ident)
        seen.add(ident)
        if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", entry["repository"]):
            raise ValueError("invalid repository: " + ident)
        if not re.fullmatch(r"[0-9a-f]{40}", entry["commit"]):
            raise ValueError("full commit required: " + ident)
        path = entry["path"]
        if any(p in {"", ".", ".."} for p in path.split("/")) or "\\" in path or any(ord(c)<32 for c in path):
            raise ValueError("invalid path: " + ident)
        if entry["state"] not in STATES or entry["kind"] not in KINDS or entry["review"] not in REVIEWS or entry["novelty"] not in NOVELTY:
            raise ValueError("invalid classification: " + ident)
    return len(seen)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, default=Path(__file__).resolve().parents[1]/"catalog.json")
    parser.add_argument("--markdown", action="store_true")
    args = parser.parse_args()
    doc = json.loads(args.catalog.read_text(encoding="utf-8"))
    count = validate(doc)
    if args.markdown:
        for entry in doc["entries"]:
            title = entry["title"].replace("[", "\\[").replace("]", "\\]")
            print(f"- [{title}]({source_url(entry)}) - {entry['state']}; {entry['review']}; novelty: {entry['novelty']}")
    else:
        print(f"PASS: {count} structurally valid records; mathematics NOT checked.")

if __name__ == "__main__":
    main()
