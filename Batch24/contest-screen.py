from pathlib import Path
import sys,json,csv,re
C,D,B=map(Path,sys.argv[1:])
records=[]
for i,r in enumerate(json.load(open(C/'lean_workbook.json'))):
    records.append((f'Workbook#{i}',str(r.get('natural_language_statement',''))+' '+str(r.get('formal_statement',''))))
for corpus in ['miniF2F','ProofNet','compfiles']:
    for f in (C/corpus).rglob('*'):
        if f.is_file() and f.suffix in ('.lean','.jsonl'):
            s=f.read_text(errors='replace')
            chunks=s.splitlines() if f.suffix=='.jsonl' else re.split(r'(?=\b(?:theorem|lemma|example)\s)',s)
            for i,x in enumerate(chunks): records.append((f'{corpus}/{f.relative_to(C/corpus)}#{i}',x[:4000]))
for root,tag in [(D/'Mathlib','Mathlib'),(B/'LeanMathProofs','Prior'),(B/'Errata','PriorErrata')]:
    for f in root.rglob('*.lean'):
        s=f.read_text(errors='replace')
        for i,x in enumerate(re.split(r'(?=\b(?:theorem|lemma|example)\s)',s)): records.append((f'{tag}/{f.relative_to(root)}#{i}',x[:4000]))
for row in csv.DictReader(open(B/'CATALOG.csv',encoding='utf-8-sig')):
    records.append(('PriorCatalog/'+row['module'],' '.join(str(x) for x in row.values())))
print('ACTUAL RECORDS',len(records),flush=True)
# Each group is a conjunction of regex fingerprints; multiple groups are alternatives.
S={
'Cayley2024Q1':[['right.?angl|right triangle','isosceles','\\b45\\b','\\bAX\\b|\\bCY\\b'],['\\b90\\b','\\b180\\b','\\b45\\b','\\bABX\\b|\\bCBY\\b']],
'Cayley2024Q2':[['score|marks','\\b80\\b','\\b25\\b','\\b15\\b','\\b6\\b'],['\\b80\\b','5\\s*\\*\\s*a','6\\s*\\*\\s*b','6\\s*\\*\\s*d']],
'Cayley2024Q3':[['digit','\\b39\\b','\\b2024\\b'],['\\b351\\b','\\b702\\b','\\b1053\\b','\\b1404\\b']],
'Cayley2025Q1':[['two.digit|2.digit','\\b89\\b','digit'],['10\\s*\\*\\s*a','b\\s*\\^\\s*2','\\b89\\b|a\\s*=\\s*8']],
'Cayley2025Q3':[['cuboid|block','water|tank','\\b7\\b','\\b8\\b'],['\\b420\\b','\\b140\\b','\\bwater\\b|volume']],
'Cayley2025Q5':[['keypad|rotated pad','\\b1110\\b|PIN'],['\\b111\\b','\\b185\\b','\\b222\\b','\\b555\\b']],
'Cayley2026Q1':[['cayley','hamilton','maclaurin','money|pound'],['money|pound|transfer','\\b37\\b','\\b20\\b','\\b8\\b']],
'Cayley2026Q3':[['rhombus','trapez','perimeter','rectangle'],['rhombus','10%|0\\.8|0\\.6','rectangle']],
'Cayley2026Q4':[['triangle','midpoint','\\bAB\\b','\\bAD\\b','\\bCD\\b','\\bBD\\b'],['isosceles','\\bDEF\\b','\\bBCD\\b|\\bBD\\b']],
'Hamilton2025Q1':[['water|tank','column|cylinder','\\b50\\b','\\b30\\b'],['water|tank','\\b200\\b','\\b600\\b']],
'Hamilton2025Q3':[['parallelogram','\\bAX\\b','\\bAC\\b','\\bCX\\b','\\bXB\\b'],['parallelogram','\\b24\\b','\\b25\\b','\\b5\\b','\\b7\\b']],
'Hamilton2025Q4':[['keypad|rotated pad','2025|9085'],['\\b9085\\b','\\b1817\\b']],
'Hamilton2026Q2':[['fractional part|fract','\\b20\\b','\\b26\\b','\\b92\\b|\\b91\\b'],['\\b92\\b','\\b276\\b','fract|fractional']],
'Hamilton2026Q5':[['fraction','increase|increas','\\b10\\b','\\b25\\b','\\b24\\b'],['x\\s*\\+\\s*10','\\b25\\b','\\b24\\b','\\b20\\b']],
'Maclaurin2024Q1':[['cycling|cyclist','\\b36\\b','\\b15\\b','\\b60\\b'],['predict','\\b36\\b','\\b12\\b','distance']],
'Maclaurin2024Q2':[['\\b100\\b','sum','product','\\b10199\\b|different integers'],['\\b10199\\b','\\b9999\\b']],
'Maclaurin2024Q5':[['similar','right.angl|right triangle','\\b1\\b','\\b5\\b','area','\\b8\\b'],['a\\s*\\+\\s*1','b\\s*\\+\\s*5','\\b16\\b']],
'Maclaurin2025Q1':[['cuboid','water|tank','\\b360\\b','\\b10\\b'],['\\b2160\\b','\\b360\\b','water|volume']],
'Maclaurin2025Q5':[['n\\s*\\+\\s*20','m\\s*\\+\\s*25'],['\\b115\\b','\\b45\\b','\\b70\\b','divisib|dvd']],
'Maclaurin2026Q2':[['pentagon','square','29\\s*/\\s*30|29.*30','area'],['\\b1\\s*/\\s*6','\\b2\\s*/\\s*5','29\\s*/\\s*30|square']],
'Maclaurin2026Q5':[['isosceles','trapez','\\b7\\b','\\b9\\b','\\b3\\b','\\bAE\\b|\\bEB\\b'],['trapez','sqrt.?\\s*7','\\b9\\b']],
}
rs=[(n,s.lower()) for n,s in records]
for name, groups in S.items():
    series,year,q=re.fullmatch(r'([A-Z][a-z]+)(\d{4})Q(\d+)',name).groups()
    sr=re.compile(series+r'[^\n]{0,45}'+year+r'[^\n]{0,25}(?:q(?:uestion)?|p(?:roblem)?|[HCM])[ _:]?'+q+r'\b',re.I)
    ps=[[re.compile(p,re.I) for p in group] for group in groups]
    hits=[]
    for label,s in rs:
        if (series.lower() in s and sr.search(s)) or any(all(z.search(s) for z in group) for group in ps):
            hits.append((label,' '.join(s.split())[:400]))
    print(name,len(hits),flush=True)
    for i,s in hits: print(' ',i)
