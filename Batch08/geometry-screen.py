import json,re,pathlib,sys
base, mathlib, previous = map(pathlib.Path, sys.argv[1:4])
# Usage: python geometry-screen.py CORPUS_DIR MATHLIB_ROOT HISTORICAL_REPO
rules={
'CIMC2020A6':[('90players','54','league'),('89','90','54','tie','match'),('league','90','54','71')],
'CIMC2020B2a3':[('tanka','tankb','depth','10','8','6'),('tank','10','8','6','5','9','8','depth')],
'CIMC2020B2b':[('tankc','tankd','31','20','pyramid'),('inverted','pyramid','31','496','drain')],
'CIMC2019A6':[('sector','cones','lateralsurface','ratio','2:1'),('cones','circumferences','paper','2:1'),('cones','sector','sqrt10','volume')],
'CIMC2019B2d':[('grid','104','two-digit','non-zero'),('grid','104','20*a','11*b','11*c','2*d'),('grid','104','a','b','c','d','digit')],
'CIMC2019B3c':[('chocolate','table','person2019'),('chocolate','9','19','25','2019')],
'CIMC2018A5':[('p(1,1)','q(4,5)','r(a,b)'),('triangle','(1,1)','(4,5)','area6'),('triangle','3*(b-1)','4*(a-1)','12')],
'CIMC2018B2d':[('julio','1/3000','red'),('balls','10','18','1/3000','black','gold'),('probability','4860','14580000')],
'CIMC2018B3c':[('wx','mn','zy','2541'),('trapezoid','2541','3/4'),('trapezoid','2541','763','847')],
'CIMC2017A6':[('2×3grid','r','s','t','sameletter'),('2times3','sameletter','r','s','t'),('2x3','grid','sameletter','r','s','t')]
}
def norm(s): return re.sub(r'\s+','',s.lower())
def matches(s):
 v=norm(s)
 return [k for k,g in rules.items() if any(all(norm(q) in v for q in a) for a in g)]
def scan(name,rows):
 counts={k:0 for k in rules}; n=0
 for idx,v in rows:
  n+=1
  for k in matches(v):
   counts[k]+=1
   print(name,'hit',k,idx)
 print(name,'records',n,'counts',counts)
print('rules',rules)
wb=json.loads((base/'lean_workbook.json').read_text())
scan('Workbook',((i,' '.join(str(r.get(f,'')) for f in ('natural_language_statement','formal_statement','answer'))) for i,r in enumerate(wb)))
scan('miniF2F',((str(f.relative_to(base)),v) for f in (base/'miniF2F').rglob('*.lean') for v in re.split(r'(?=^theorem )',f.read_text(errors='ignore'),flags=re.M)))
scan('ProofNet',((str(f.relative_to(base)),v) for f in (base/'ProofNet').rglob('*.jsonl') for v in f.read_text(errors='ignore').splitlines()))
for name,d in [('Compfiles',base/'compfiles'/'Compfiles'),('Mathlib',mathlib/'Mathlib'),('382 published',previous/'LeanMathProofs')]:
 scan(name,((str(f.relative_to(d)),f.read_text(errors='ignore')) for f in d.rglob('*.lean') if name!='382 published' or 'Batch08' not in f.relative_to(d).parts))
# published exclusion/source docs checked by identifier and same fingerprints
scan('old docs',((str(f.relative_to(previous)),f.read_text(errors='ignore')) for f in (previous).rglob('*.md') if '.git' not in f.parts and '.lake' not in f.parts))
