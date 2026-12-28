from pathlib import Path
import json,re,csv,sys
C,D,B=map(Path,sys.argv[1:4])
records=[]
for i,r in enumerate(json.load(open(C/'lean_workbook.json'))):
 records.append((f'Workbook#{i}',str(r.get('natural_language_statement',''))+' '+str(r.get('formal_statement',''))))
for corpus in ['miniF2F','ProofNet','compfiles']:
 for f in (C/corpus).rglob('*'):
  if f.is_file() and f.suffix in ['.lean','.jsonl']:
   t=f.read_text(errors='replace')
   chunks=t.splitlines() if f.suffix=='.jsonl' else re.split(r'(?=\b(?:theorem|lemma|example)\s)',t)
   for i,x in enumerate(chunks):records.append((f'{corpus}/{f.relative_to(C/corpus)}#{i}',x[:4000]))
for root,tag in [(D/'Mathlib','Mathlib'),(B/'LeanMathProofs','Prior'),(B/'Errata','PriorErrata')]:
 for f in root.rglob('*.lean'):
  for i,x in enumerate(re.split(r'(?=\b(?:theorem|lemma|example)\s)',f.read_text(errors='replace'))):records.append((f'{tag}/{f.relative_to(root)}#{i}',x[:4000]))
for r in csv.DictReader(open(B/'CATALOG.csv',encoding='utf-8-sig')):
 records.append(('PriorCatalog/'+r['module'],' '.join(str(x) for x in r.values())))
print('ACTUAL RECORDS',len(records),flush=True)
# Distinctive anchors/symbolic patterns and source name/year aliases. Each group is conjunction.
spec={
'UKMTJMO2019B1':(['jmo','imo','word-sum','word sum','alphametic'],[['jmo','imo','three|3'],['150','250','450','750','digit']]),
'UKMTJMO2019B2':(['8000'],[['8000','square','positive|integer|minimum'],['8000','200','square|pow|\\^']]),
'UKMTJMO2019B5':(['clock','24-hour','24 hour','digital'],[['clock','24','digit','450|5'],['hour','minute','digit','5','450']]),
'UKMTJMO2021B1':(['crossnumber','cross-number','cross number','83','81'],[['cross.?number','square','prime'],['83','16','81','36','digit|grid']]),
'UKMTJMO2021B4':(['abbc','bca','cab','word-sum','word sum'],[['abc','bca','cab','abbc'],['198','981','819','1998']]),
'UKMTJMO2021B5':(['400','sally'],[['eighth|8th','400','sequence|fibonacci'],['400','8\\s*\\*\\s*a','13\\s*\\*\\s*b']]),
'UKMTJMO2022B2':(['quadrilateral','360','four angles'],[['quadrilateral','two.digit|2.digit','angle','grid'],['360','20\\s*\\*\\s*a','11\\s*\\*\\s*b','11\\s*\\*\\s*c']]),
'UKMTJMO2022B4':(['dice','die','tower'],[['dice|die','tower|stack','odd','four|wall'],['dice|die','opposite','odd','7']]),
'UKMTJMO2023B5':(['123456789','31234567896'],[['123456789','divisib','eight|8'],['31234567896']]),
'UKMTJMO2023B6':(['five circles','five.circle','color','colour'],[['five circles','five line','three colou?rs'],['colou?ring','cycle','leaf','36']]),
'UKMTJMO2024B3':(['circumference','adjacent','circle','cyclic'],[['circle|circumference|cyclic','odd','even','adjacent','differ|consecutive']]),
'UKMTJMO2024B4':(['199','piggy','pennies'],[['piggy bank','penn','half'],['199','98','coin|penn|pound|19998'],['98\\s*\\*\\s*x','199\\s*\\*\\s*y']]),
'UKMTJMO2024B6':(['pair','2n','2*n','2 * n'],[['2\\s*\\*?\\s*n','pair','sum','divisib|multiple','3']]),
'UKMTJMO2025Q1':(['286','143'],[['286','square','shaded'],['143','11','13','rectangle|square']]),
'UKMTJMO2025Q2':(['4329','bank card','code'],[['four.digit','twice','three times','multiple of 9'],['4329','digit']]),
'UKMTJMO2025Q4':(['prime','a+24','a + 24'],[['prime','a\\s*\\+\\s*6','a\\s*\\+\\s*12','a\\s*\\+\\s*18','a\\s*\\+\\s*24'],['prime','5','11','17','23','29','progression']]),
'UKMTJMO2025Q6':(['2025','2048','4095'],[['2025','sum of.*(factors|divisors)','odd'],['2048','4095','sigma|divisor|factor']]),
'UKMTJMO2026Q1':(['yums','2026','1842'],[['yums','yum','2026'],['1842','184','2026']]),
'UKMTJMO2026Q2':(['consecutive','product','n*(n+1)'],[['product','three consecutive','sum','three consecutive'],['n\\s*\\*\\s*\\(n\\s*\\+\\s*1\\)','n\\s*\\+\\s*2','divisib|dvd','3']]),
'UKMTJMO2026Q3':(['blackbeard','brownbeard','gold coins'],[['blackbeard','brownbeard'],['coins','half','3','divisible by 3']]),
'UKMTJMO2026Q4':(['cube','vertices','vertex'],[['cube','three','vertices','face','32|ways'],['cube','vertex','triple','face']]),
'UKMTJMO2026Q6':(['central square','3x3','3 × 3','3 by 3','3 \\times 3'],[['3.{0,4}(x|×|by|\\*)?.{0,4}3','central|center|centre','walk|path|stone','2n|2\\s*\\*\\s*n'],['8\\s*\\^','4','corner','centre|center','walk|path']])
}
spec.update({
'UKMTJMO2019B4':(['quarter circle','quarter-circle','shaded'],[['quarter.?circle','3','4','shaded','area'],['25','pi','quarter.?circle','triangle']]),
'UKMTJMO2021B2':(['pizza','pasta','chilli','chili'],[['pizza','pasta','chilli|chili','53','107']]),
'UKMTJMO2023B3':(['bus','bus stop','passenger'],[['bus','five','stop','passenger'],['bus','stop','passenger','x-2|x -2|x- 2|x - 2']])
})
records=[(l,s.lower()) for l,s in records]
for name,(anchors,groups) in spec.items():
 if len(sys.argv)>4 and name not in sys.argv[4:]: continue
 year,q=re.fullmatch(r'UKMTJMO(\d{4})([BQ]\d+)',name).groups()
 src=re.compile(r'(?:junior.mathematical.olympiad|ukmt.?jmo|jmo)[^\n]{0,45}'+year+r'[^\n]{0,30}'+q+r'\b',re.I)
 pats=[[re.compile(p,re.I) for p in g] for g in groups]
 hits=[]
 for label,s in records:
  if (('jmo' in s or 'junior mathematical olympiad' in s) and src.search(s)) or (any(a in s for a in anchors) and any(all(p.search(s) for p in g) for g in pats)):
   hits.append((label,' '.join(s.split())[:450]))
 print(name,len(hits),flush=True)
 for l,s in hits:print(' ',l,s)
