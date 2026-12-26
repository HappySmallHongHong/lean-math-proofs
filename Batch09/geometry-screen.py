import json,re,pathlib,sys
C, mathlib, B = map(pathlib.Path,sys.argv[1:4])
M=mathlib/'Mathlib'
# Usage: python geometry-screen.py CORPUS_DIR MATHLIB_ROOT HISTORICAL_REPO
rules={
'Fermat2023Q18':[('grasshopper','162','158'),('162','158','323','jump'),('n%4','162','158')],
'Fermat2023Q21':[('1,2,4,5,6,9,10,11,13',),('circle','square','9','11','13','neighbor')],
'Fermat2023Q24':[('quadrilateral','2205','224'),('224','4410','16660'),('2205','224','right')],
'Fermat2024Q20':[('cone','cylinder','41/96'),('cone','cylinder','halfradius','halfheight'),('cone','cylinder','halftheradius')],
'Fermat2024Q21':[('7,1,5','9,3,7','8,2,6'),('7&1&5','9&3&7','8&2&6'),('adding','row','column','7','9','11','3×3'),('a+2*x=7','a+2*y=1')],
'Fermat2024Q22':[('ac+bd-ad-bc','64'),('a*c+b*d-a*d-b*c','64'),('ac+bd-ad-bc','distinct'),('a-b','c-d','distinct','10','64')],
'Fermat2024Q23':[('de+bc','288','120'),('288','120','50','triangle'),('xz','y^2','288','120')],
'Fermat2025Q19':[('y=mx+7','trapezoid'),('5/m+7/m','3'),('mx+7','trapez')],
'Fermat2025Q21':[('triangle','area','54','integer','right'),('a*b=108','a^2+b^2=c^2'),('a*b=108','15')],
'CIMC2021A6':[('sock','6pairs','matchingpair'),('sock','240','495'),('sock','16/33'),('sock','12','4','exactlyone')]
}
def norm(s):return re.sub(r'\s+','',s.lower().replace('\\,','').replace('\\cdot','*').replace('\\times','×').replace('\\left','').replace('\\right',''))
def check(label,rows):
 counts={k:0 for k in rules}; n=0
 for ident,txt in rows:
  n+=1; s=norm(txt)
  for k,pats in rules.items():
   if k.lower() in s or any(all(norm(t) in s for t in pat) for pat in pats):
    counts[k]+=1
    if counts[k]<=4:print('HIT',label,k,ident)
 print(label,'records',n,'counts',counts,flush=True)
def files(path,glob):
 return ((str(p.relative_to(path)),p.read_text(errors='replace')) for p in path.rglob(glob) if '.git' not in p.parts)
def blocks(path):
 for f,t in files(path,'*.lean'):
  for i,s in enumerate(re.split(r'(?m)^\s*(?=(?:theorem|lemma|def)\s)',t)):
   yield f+':'+str(i),s
w=json.load(open(C/'lean_workbook.json'))
check('WorkbookPlus',((str(i),str(r.get('natural_language_statement',''))+'\n'+str(r.get('formal_statement',''))) for i,r in enumerate(w)))
check('miniF2F',blocks(C/'miniF2F'))
check('ProofNet source',blocks(C/'ProofNet'))
check('ProofNet datasets',((f+':'+str(i),line) for f,t in files(C/'ProofNet','*.jsonl') for i,line in enumerate(t.splitlines())))
check('Compfiles',blocks(C/'compfiles'))
check('Mathlib',blocks(M))
check('442 baseline',files(B/'LeanMathProofs','*.lean'))
check('historical project docs',files(B,'*.md'))
