"""Render both indexes from editions/current.json. Stdlib only, no network."""
from pathlib import Path
import argparse, json, re
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("lean", type=Path, help="path to lean-proofs checkout")
parser.add_argument("--write", action="store_true", help="replace only marked blocks")
opt = parser.parse_args()
data = json.loads((root/"current.json").read_text())
seen = set()
papers, proofs = [], []
for row in data["papers"]:
    key = row["id"]
    ident = key.split("v")[0]
    if not re.fullmatch(r"\d{4}\.\d{5}v[1-9]\d*", key) or ident in seen:
        raise ValueError(key)
    seen.add(ident)
    for field in ("source","proof"):
        if not re.fullmatch(r"https://github\.com/taecoshida/[\w.-]+/(tree|blob)/[0-9a-f]{40}/[^ \n|]+", row[field]):
            raise ValueError(row[field])
    if "/mathematical-discoveries/" in row["source"]:
        rel = row["source"].split("/tree/")[1].split("/",1)[1]
        if not rel.endswith("/"+key) or not (root.parent/rel/"main.tex").is_file():
            raise ValueError(rel)
    for k in ("title","scope"):
        if any(c in row[k] for c in "|\r\n"):
            raise ValueError(k)
    link = f'[{key}](https://hexagonmath.org/{key})'
    papers.append(f'| {link} | {row["title"]} | [TeX]({row["source"]}) · [Lean]({row["proof"]}) |')
    proofs.append(f'| {link} | [{row["title"]}]({row["proof"]}) | {row["scope"]} |')
if not seen:
    raise ValueError("Empty catalog")
start, end = "<!-- papers:start -->", "<!-- papers:end -->"
from timeline import render
timeline = root.parent / "RESEARCH_TIMELINE.md"
content = render(root, data["papers"])
changes = {}
if not timeline.exists() or timeline.read_text() != content:
    changes[timeline] = content
for path, lines in [(root.parent/"README.md", papers), (opt.lean/"README.md", proofs)]:
    before = path.read_text()
    if before.count(start)!=1 or before.count(end)!=1 or before.index(start)>before.index(end):
        raise ValueError(path)
    left, rest = before.split(start)
    prev, right = rest.split(end)
    old = dict(re.findall(r"\[(\d{4}\.\d{5})v(\d+)\]",prev))
    for ident, version in old.items():
        if not any(r["id"].split("v")[0]==ident and int(r["id"].split("v")[1])>=int(version) for r in data["papers"]):
            raise ValueError("Removal or rollback: "+ident)
    after = left+start+"\n\n"+("| Hexagon | Preprint | Sources |" if lines is papers else "| Hexagon | Lean entry point | Selected scope |")+"\n|---|---|---|\n"+"\n".join(lines)+"\n\n"+end+right
    if before!=after:
        changes[path]=after
if changes and not opt.write:
    raise SystemExit("Stale index: "+str(list(changes)))
for path, content in changes.items():
    path.write_text(content)
print(len(seen),"records checked,",len(changes),"files updated")
