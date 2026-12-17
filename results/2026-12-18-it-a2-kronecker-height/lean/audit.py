"""Clean build, kernel replay, and checked declaration axiom audit."""
import os, subprocess,sys,shutil,tempfile,re,json,time
from pathlib import Path
from hashlib import sha256
from datetime import datetime,timezone
root=Path(__file__).resolve().parent
mods=["IT_A2_Blind","Spectrum","Wedge","Mixed","RatioTwo","RatioLower","Extremizer","Grid","RatioExact","Gap","Classification","EvenClass","ClosedForm"]
lean=Path(shutil.which(sys.argv[1] if len(sys.argv)>1 else "lean")).resolve()
if not (lean.parent/("leanchecker"+lean.suffix)).exists():
    toolchain=Path(subprocess.check_output([str(lean),"--print-prefix"],cwd=root).decode("utf-8").strip())
    lean=toolchain/"bin"/("lean"+lean.suffix)
audit={"modules":mods,"source_hashes":{},"isolated_build":True,"commands":[],"axioms":{}}
allowed={"propext","Classical.choice","Quot.sound"}
expected=set()
def now(): return datetime.now(timezone.utc).isoformat()
if True:
    tmp = root/'build'
    tmp.mkdir(exist_ok=True)
    wd=Path(tmp)
    env=dict(os.environ,LEAN_PATH=str(wd),PATH=str(lean.parent)+os.pathsep+os.environ["PATH"])
    env.pop("LEAN_SRC_PATH",None)
    cmds=[("lean","--version")]
    for m in mods:
        raw=(root/(m+".lean")).read_bytes()
        assert not re.search(rb"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern)\b",raw),m
        audit["source_hashes"][m+".lean"]=sha256(raw).hexdigest()
        body=raw.decode("utf-8-sig")
        for name in re.findall(r"^#print axioms (\S+)",body,re.M):
            expected.add(name if "." in name else ("SquareHeight.Spectrum." if m=="Spectrum" else "SquareHeight.")+name)
        shutil.copyfile(root/(m+".lean"),wd/(m+".lean"))
        cmds.append(("lean","--trust=0","-DwarningAsError=true","-o",m+".olean",m+".lean"))
    cmds.append(("leanchecker","-v",*mods))
    with (root/"ClosedForm_Replay.txt").open("w",encoding="utf-8") as log:
        for m,h in audit["source_hashes"].items():
            print("SHA-256",m,h,file=log)
        for cmd in cmds:
            print(now(),"$",*cmd,file=log,flush=True)
            t0=time.monotonic()
            exe=lean.parent/(cmd[0]+lean.suffix)
            p=subprocess.run([str(exe),*cmd[1:]],env=env,cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)
            s=p.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
            print(s,"Exit code =",p.returncode,file=log,flush=True)
            audit["commands"].append({"command":list(cmd),"exit_code":p.returncode,"seconds":round(time.monotonic()-t0,3)})
            assert p.returncode==0 and "sorryAx" not in s,s
            if cmd[1]=="--version":audit["version"]=s.strip()
            if cmd[0]=="leanchecker":assert all("replaying "+m in s for m in mods),s
            for name,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s):
                audit["axioms"][name]=[a.strip() for a in axs.split(",")]
        assert set(audit["axioms"])==expected,(set(audit["axioms"])-expected,expected-set(audit["axioms"]))
        assert all(set(v)<=allowed for v in audit["axioms"].values())
        audit["result"]="PASS"
        audit["audited_declarations"]=len(expected)
        print(now(),"PASS",len(expected),"audited declarations",file=log)
(root/"ClosedForm_Audit.json").write_text(json.dumps(audit,indent=2)+"\n",encoding="utf-8")
print("PASS",len(mods),"modules,",len(expected),"audited declarations")

