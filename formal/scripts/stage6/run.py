import subprocess, json, os, sys, tempfile
sys.path.insert(0,'.')
from shapes import SHAPES
LISTS='/tmp/bin/lists'
def interp(src, n):
    d=tempfile.mkdtemp(dir='/tmp/diff6')
    p=os.path.join(d,'t.ume')
    open(p,'w').write(src+f'\n(example (f {n}) => -1)\n')
    out=subprocess.run([LISTS,'test',p],capture_output=True,text=True).stdout
    j=json.loads(out)
    if 'failures' in j: return 'ok'
    return 'ERR:'+j['errors'][0]['message']
def js(src, n):
    d=tempfile.mkdtemp(dir='/tmp/diff6')
    p=os.path.join(d,'t.ume')
    open(p,'w').write('(export f)\n'+src+'\n')
    subprocess.run([LISTS,'compile',p,'--out',d+'/o'],capture_output=True,text=True)
    drv=os.path.join(d,'o','drv.mjs')
    open(drv,'w').write(f'import {{ f }} from "./t.js";\ntry {{ const r = f({n}); console.log("ok"); }} catch (e) {{ console.log("ERR:" + e.message); }}\n')
    out=subprocess.run(['node','--stack-size=4096',drv],capture_output=True,text=True)
    return (out.stdout.strip() or ('CRASH:'+out.stderr.strip().splitlines()[-1] if out.stderr.strip() else 'none'))
if __name__ != "__main__": pass
else:
  which=sys.argv[1]; ns=[int(x) for x in sys.argv[2:]]
  for name in [which] if which!='all' else SHAPES:
      for n in ns:
          print(name, n, 'interp=', interp(SHAPES[name], n), 'js=', js(SHAPES[name], n), flush=True)
