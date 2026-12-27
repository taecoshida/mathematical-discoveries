"""Verify all versioned PDFs and sources. Optionally run Tectonic in scratch space."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    records = json.loads((root / "manifest.json").read_text(encoding="utf-8"))
    if len(records) != 9 or len({r["hexagon"] for r in records}) != 9:
        raise SystemExit("Expected nine distinct versioned papers")
    for record in records:
        source = root / record["hexagon"]
        if set(p.name for p in source.iterdir()) != set(record["sha256"]):
            raise SystemExit(f"Unexpected file list in {source.name}")
        for name, expected in record["sha256"].items():
            data = (source / name).read_bytes()
            if hashlib.sha256(data).hexdigest() != expected:
                raise SystemExit(f"Checksum mismatch in {source.name}/{name}")
        print(f"{source.name}  {len(record['sha256'])} files verified", flush=True)
        if args.build:
            with tempfile.TemporaryDirectory() as work:
                for name in record["sha256"]:
                    if name.endswith((".tex", ".bib")):
                        shutil.copyfile(source / name, Path(work) / name)
                subprocess.run(["tectonic", "--untrusted", record["tex"]], cwd=work, check=True)
                out = Path(work) / Path(record["tex"]).with_suffix(".pdf")
                if not out.read_bytes().startswith(b"%PDF-"):
                    raise SystemExit(f"No PDF produced for {source.name}")


if __name__ == "__main__":
    main()
