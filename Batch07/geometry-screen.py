import json,re,pathlib,sys
base, mathlib, previous = map(pathlib.Path, sys.argv[1:4])
# Usage: python geometry-screen.py CORPUS_DIR MATHLIB_ROOT HISTORICAL_REPO
rules={
'CIMC2025A6':[('[2x]+[3x]+[5x]+[7x]','2025'),('floor','2*x','3*x','5*x','7*x','2025'),('integerpart','2x','3x','5x','7x','2025')],
'CIMC2025B2d':[('blaise','consecutive','10'),('randomnumbergenerator','consecutive','3','10'),('listexactly10','consecutive2')],
'CIMC2024A5':[('lakshmi','95','7'),('95rows','7columns','5'),('table','95','665','exactly5')],
'CIMC2024A6':[('diameter','multipleof3','multipleof2','eight'),('diameter','multipleof3','multipleof2','8'),('diameter','29/35','circle')],
'CIMC2024B1c':[('pqrs','180','c+2','2c'),('p(28,4)','q(c,c)','r(25,c+2)'),('quadrilateral','28,4','25','180')],
'CIMC2024B2d':[('errol','endurance'),('endurance','12','8','4','5','triples'),('12km/h','8km/h','4km/h','5hours')],
'CIMC2023B2d':[('reversedigit','rdsum','four-digit'),('rd sum','1001','110'),('3883','rdsum'),('four-digit','rdsum')],
'CIMC2022B2c':[('quadrilateral','(2m)x','28n','2022'),('pqrs','4m','28n','2022'),('7n','2m','1011','area')],
'CIMC2022B3c':[('beatrice','hieu','13/200'),('scooter','13/200','15'),('scooter','120/11','probability')],
'CIMC2021B2c':[('circle','radiusof25','radiusof16','tangent'),('circles','centresp','q','radius','25','16'),('tangent','25','16','400/81')]
}
def norm(s):return re.sub(r'\s+','',s.lower())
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
for name,d in [('Compfiles',base/'compfiles'/'Compfiles'),('Mathlib',mathlib/'Mathlib'),('322 published',previous/'LeanMathProofs')]:
 scan(name,((str(f.relative_to(d)),f.read_text(errors='ignore')) for f in d.rglob('*.lean') if name!='322 published' or 'Batch07' not in f.relative_to(d).parts))
