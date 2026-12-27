import pathlib,re,json,subprocess,concurrent.futures
base=pathlib.Path('../shared-lean419')
pats={a:v for a,v in json.load(open('patterns.json')).items()}
dirs={'Pinned Mathlib':base/'repo/.lake/packages/mathlib/Mathlib','compfiles':base/'corpora/compfiles','miniF2F':base/'corpora/miniF2F','ProofNet':base/'corpora/ProofNet','formal-science':base/'corpora/formal-science','pending B23 baseline':pathlib.Path('baseline_lean/LeanMathProofs')}
for name,d in dirs.items():
 fs=list(d.rglob('*.lean'));print('\nCORPUS',name,len(fs),flush=True)
 def one(t):
  a,p=t;r=subprocess.run(['rg','-i','-l','-g','*.lean','-e',p,str(d)],text=True,capture_output=True)
  assert r.returncode in (0,1),(a,r.stderr)
  out=r.stdout.splitlines()
  data=[]
  for fn in out[:16]:
   text=pathlib.Path(fn).read_text(errors='replace');m=re.search(p,text,re.I);data.append((str(pathlib.Path(fn).relative_to(d)),text[max(0,m.start()-65):m.end()+100]))
  return a,len(out),data
 with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
  for a,k,data in ex.map(one,pats.items()):print(a,k,data,flush=True)
