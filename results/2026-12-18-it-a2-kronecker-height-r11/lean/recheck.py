import os,sys,subprocess,shutil
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
subprocess.run([sys.executable,'audit.py'],check=True)
shutil.copyfile('PaperAudit.lean','build/PaperAudit.lean')
os.chdir('build')
os.environ['LEAN_PATH']=str(Path.cwd())
subprocess.run(['lean','--trust=0','-DwarningAsError=true','-o','PaperAudit.olean','PaperAudit.lean'],check=True)
subprocess.run(['leanchecker','-v','PaperAudit'],check=True)
