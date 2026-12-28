"""Generate the public theorem timeline from reviewed public metadata only."""
from datetime import datetime
import json
import re

HOST = "https://hexagonmath.org/"
GIT = "https://github.com/taecoshida/"
REPOS = {"mathematical-discoveries", "lean-proofs", "line-sum-homotopy-types", "knudsen-weinberger"}


def path_check(value):
    if not re.fullmatch(r"[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*", value) or ".." in value:
        raise ValueError(value)
    return value


def pinned(url):
    repo, kind, sha, path = url.removeprefix(GIT).split("/", 3)
    if not url.startswith(GIT) or repo not in REPOS or kind not in ("tree", "blob") or not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError(url)
    path_check(path)
    return url


def plain(value):
    if not value.strip() or re.search(r"[\r\n|<>\[\]@]|://", value):
        raise ValueError(value)
    return value


def render(root, papers):
    records = json.loads((root / "timeline.json").read_text())
    index = {p["id"].split("v")[0]: p for p in papers}
    if set(index) != set(records):
        raise ValueError("Review the public timeline for every indexed work")
    lines = ["# Research Timeline", "",
             "[Tae Coshida](https://orcid.org/0009-0005-8592-8389) · [Research index](README.md) · [Lean coverage](https://github.com/taecoshida/lean-proofs#hexagon) · [Source data](editions/timeline.json)", "",
             "First appearance means the earliest identified Hexagon version of this work containing the stated result. It does not establish discovery time, priority across publications or peer review. These are AI-assisted preprints. Follow the linked papers for full hypotheses, attribution and prior work.", "",
             "The overview uses the work’s **publishedAt** in UTC. Each revision links to its own API record. **versionCreatedAt** is reproduced as supplied, without assuming a time zone or a separate release time. For revisions after v1 the exact public release instant remains unconfirmed. For 03617 and 03780 the December 17 and 18 entries are creation dates. Both works were published on December 19 UTC.", "",
             "The tables include theorem statements and selected consequences. The first-version link opens the original record. Statement and proof links use the indexed edition unless marked archival. Formal links point to related Lean sources or maps, with scope given by the verification index. A dash means no individual mapping here.", "",
             "| First Hexagon publication (UTC) | Work | Indexed version |", "|---|---|---|"]
    details = []
    for key, rec in sorted(records.items(), key=lambda pair: pair[1]["publishedAt"]):
        p = index[key]
        for field in ("source", "proof"):
            pinned(p[field])
        version = int(p["id"].split("v")[1])
        title = plain(p["title"])
        pub = rec["publishedAt"]
        datetime.strptime(pub, "%Y-%m-%dT%H:%M:%S.%fZ")
        times = rec["versionCreatedAt"]
        if len(times) != version or times != sorted(times) or not rec["results"]:
            raise ValueError("Incomplete version history for " + key)
        link = f"[{p['id']}]({HOST}{p['id']})"
        anchor = "work-" + key.replace(".", "-")
        lines.append(f"| [{pub}]({HOST}api/v1/works/{key}) | [{title}](#{anchor}) | {link} |")
        details.extend(["", f'<a name="{anchor}"></a>', "", f"## {title}", "", f"{link} · [Formal entry]({p['proof']}) · {plain(p['scope'])}", "",
                        "| Version | Created (source value) | Metadata |", "|---|---|---|"])
        for n, stamp in enumerate(times, 1):
            datetime.strptime(stamp, "%Y-%m-%d %H:%M:%S")
            details.append(f"| [v{n}]({HOST}{key}v{n}) | {stamp} | [API]({HOST}api/v1/works/{key}v{n}) |")
        details.extend(["", "| First version | Statement | Result | Paper proof | Formal source |", "|---|---|---|---|---|"])
        seen = set()
        for r in rec["results"]:
            n = r["first"]
            label, result = plain(r["label"]), plain(r["result"])
            if type(n) is not int or not 1 <= n <= version or (label, result) in seen:
                raise ValueError(result)
            seen.add((label, result))
            file = path_check(r.get("file", rec["file"]))
            src = pinned(r.get("archive", p["source"].replace("/tree/", "/blob/") + "/" + file))
            if "/blob/" not in src or not src.endswith(".tex"):
                raise ValueError(src)
            line = r["statement"]
            if type(line) is not int or line < 1:
                raise ValueError(result)
            refs = []
            for ref in r["proof"].split(","):
                if not re.fullmatch(r"[1-9]\d*(-[1-9]\d*)?", ref):
                    raise ValueError(ref)
                refs.append(f"[L{ref}]({src}#L{ref.replace('-', '-L')})")
            if "/mathematical-discoveries/" in src and "archive" not in r:
                tex = root.parent / src.split("/blob/")[1].split("/", 1)[1]
                if max([line] + list(map(int, re.findall(r"\d+", r["proof"])))) > len(tex.read_text().splitlines()):
                    raise ValueError(result)
            formal = "—"
            if "lean" in r:
                target = p["proof"]
                if r["lean"] != "entry":
                    if not target.startswith(GIT + "lean-proofs/blob/"):
                        raise ValueError(target)
                    target = target.split("/blob/")[0] + "/tree/" + target.split("/blob/")[1].split("/")[0] + "/" + path_check(r["lean"])
                formal = f"[{'Map' if target.endswith('.md') else 'Lean'}]({target})"
            if "archive" in r:
                label += " (archive)"
            details.append(f"| [v{n}]({HOST}{key}v{n}) | [{label}]({src}#L{line}) | {result} | {' · '.join(refs)} | {formal} |")
    return "\n".join(lines + details) + "\n"
