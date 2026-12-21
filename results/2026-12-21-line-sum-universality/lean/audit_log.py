#!/usr/bin/env python3
import pathlib, re, sys, json
p = pathlib.Path(__file__).resolve().parent
s = pathlib.Path(sys.argv[1]).read_text()
order = (p / "build_order.txt").read_text().splitlines()
passed = re.findall(r"^PASS (\w+)$", s, re.M)
entries = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", s, re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = {a.strip() for _, v in entries for a in v.split(",") if a.strip()}
missing = [n for n in ["LRDiscovery.threshold_and_growth_D6","LRDiscovery.double_exponential_growth_D6","GQ.Rec.critical_attained","GQ.Rec.critical_theta","GQ.Rec.sharp_phase","GQ.alphabet_threshold","GQ.universal_fg_threshold","GQ.fg_iff_incidence_D16","GQ.ternary_sparse_dimension","GQ.ternary_separation"] if n not in {n for n,v in entries}]
unexpected = [line for line in s.splitlines() if re.search(r"\b(error|warning):", line)]
valid = passed == order and "ALL MODULES PASS" in s and not missing and used <= allowed and not unexpected
print(json.dumps(dict(status="PASS" if valid else "FAIL",modules=len(passed),expected=len(order),axiom_reports=len(entries),unique_axiom_names=len(set(n for n,v in entries)),axioms=sorted(used),missing_targets=missing,diagnostics=unexpected),indent=2))
sys.exit(0 if valid else 1)
