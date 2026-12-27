from pathlib import Path
import json,re,hashlib,csv
import sys
C,D,B = map(Path,sys.argv[1:4]) # corpus directory, pinned mathlib directory, exact B22 archive extracted root
spec={
'Hamilton2021Q4':['rectangle|corner','area','\\b6\\b','\\b4\\b','diagonal|similar'],
'Hamilton2021Q5':['x.*?y.*?z','x\\s*[-−]\\s*z','(?:x\\s*\\^\\s*2|x\\s*²|x\\s*\\*\\s*x)','(?:y\\s*\\^\\s*2|y\\s*²|y\\s*\\*\\s*y)','(?:z\\s*\\^\\s*2|z\\s*²|z\\s*\\*\\s*z)','\\b2\\b'],
'Hamilton2022Q1':['polygon|exterior|interior','\\b360\\b','\\b4\\b','\\b40\\b|\\b36\\b'],
'Hamilton2022Q2':['tetrahedr|pyramid|vertices|face sum','\\b15\\b','\\b3\\b','mean|residue|divisible'],
'Hamilton2022Q4':['mean|median','\\b58\\b','\\b80\\b','\\b40\\b'],
'Hamilton2022Q5':['square','circle|tangent','midpoint','sqrt.?\\s*5|\\b5\\b','radius'],
'Hamilton2022Q6':['robot|route|signed binar|number line','power|2\\s*\\^','odd|%\\s*2','infinit|unbound'],
'Hamilton2023Q1':['\\b2023\\b','\\b43\\b','remainder|%|mod|divid'],
'Hamilton2023Q2':['percentage|percent|0\\.003|\\b30\\b','\\b(a|m|x)\\s*\\*\\s*(b|n|y)','\\b(a|m|x)\\s*[-−]\\s*(b|n|y)'],
'Hamilton2023Q4':['parallelogram|\\bBD\\b','\\bPQ\\b','\\bPR\\b','\\bPD\\b','\\bPB\\b'],
'Hamilton2024Q1':['cycl|speed','\\b40\\b','\\b45\\b','\\b54\\b|predict|remaining'],
'Hamilton2024Q3':['group','\\b2\\b','\\b5\\b','\\b11\\b','mean|average','\\b27\\b|multiple'],
'Hamilton2024Q5':['quadratic|x\\s*\\^\\s*2|x²','erase|remove|board','\\b100\\b','integer'],
'Cayley2022Q2':['palindrom','\\b45\\b','six|6.digit|100001'],
'Cayley2022Q6':['stone|tower','colou?r','label','\\b216\\b|three'],
'Cayley2023Q1':['digit','odd','four|4.digit','divisib','1395|1935|3195|3915|9135|9315|each'],
'Cayley2023Q3':['2856|2999|8562','digit|pin|rotation|moved|3000|1000'],
'Cayley2023Q4':['rectangle','isosceles|triang','area|fraction','(?:2\\s*/\\s*n|2\\s*\\{?n|base)'],
'Cayley2023Q6':['red','blue','yellow','\\b7\\b','\\b8\\b','\\b9\\b','disc|disk|parity'],
'Maclaurin2022Q1':['water','fruit|dry','50|one half','80|105|percent'],
'Maclaurin2022Q3':['triang','\\b10\\b','arithmetic mean|arithmetic progression|2\\s*\\*\\s*b','17|side'],
'Maclaurin2023Q1':['plank|wall|ladder','\\b8\\b','\\b4\\b','\\b9\\b','\\b3\\b','\\b65\\b|slip'],
'Maclaurin2023Q3':['semicircle|semi.circle','square','diameter','touch|tangent','ratio|AX'],
'Maclaurin2023Q4':['bead|geometric progression|ratio','\\b30\\b','98|225|r\\s*\\*\\s*b|red'],
'Maclaurin2023Q5':['4\\s*(?:×|x|by|\\*)\\s*4|four.by.four','colou?r','corner','2\\s*(?:×|x|by|\\*)\\s*2|sub.square'],
'Maclaurin2023Q6':['x\\s*\\^','y\\s*\\^','z\\s*\\^','(?:m\\s*\\*\\s*n|m\\s*n)\\s*\\+\\s*1','infinit|positive|∀']
}
# Also inspect source identifiers robustly and exact symbolic numeric fingerprints where wording differs.
alt={
'Hamilton2021Q4':[r'6\s*\*.*?\^\s*2',r'2\s*[-−+]\s*(?:Real\.)?sqrt\s*3'],
'Hamilton2022Q1':[r'360',r'n\s*[-−]\s*4',r'40'],
'Hamilton2022Q2':[r'\ba\s*\+\s*b\s*\+\s*c',r'\ba\s*\+\s*b\s*\+\s*d',r'\ba\s*\+\s*c\s*\+\s*d',r'3'],
'Hamilton2022Q4':[r'58',r'80',r'median|116',r'40'],
'Hamilton2022Q5':[r'3\s*[-−]\s*(?:Real\.)?sqrt\s*5',r'tangent|circle|radius|square'],
'Hamilton2022Q6':[r'(?:2\s*\^|2\^)',r'odd|%\s*2',r'route|robot|signed'],
'Hamilton2023Q1':[r'2023',r'43',r'1980|%|mod|dvd'],
'Hamilton2023Q2':[r'\b30\b',r'b\s*\*\s*\(a\s*[-−]\s*b\)',r'\ba\b'],
'Hamilton2024Q3':[r'2\s*\*\s*a',r'5\s*\*\s*b',r'11\s*\*\s*c',r'27|19\s*\*'],
'Cayley2022Q2':[r'100001|10001',r'10010',r'45'],
'Cayley2022Q6':[r'216',r'Fin\s*3',r'colou?r|tower|stone'],
'Cayley2023Q1':[r'1395',r'1935',r'3195'],
'Cayley2023Q3':[r'2999|2856',r'856|8562|1000'],
'Cayley2023Q4':[r'2\s*/\s*n',r'2\s*/\s*n\s*\^\s*2'],
'Maclaurin2022Q1':[r'105\s*[-−]',r'100\s*\*',r'80'],
'Maclaurin2022Q3':[r'10',r'2\s*\*\s*b',r'a\s*\+\s*c',r'17|triangle'],
'Maclaurin2023Q4':[r'225|98',r'30',r'geometric|bead|y\s*\^\s*2'],
'Maclaurin2023Q6':[r'\^\s*\(\s*m\s*\*\s*n\s*\+\s*1\s*\)',r'\^\s*m',r'\^\s*n']}
patterns={k:[tuple(re.compile(v,re.I|re.S) for v in a)] + ([tuple(re.compile(v,re.I|re.S) for v in alt[k])] if k in alt else []) for k,a in spec.items()}
# Avoid broad scanning repeated regex over every huge whole source file: one declaration/paragraph at a time.
records=[]
for i,r in enumerate(json.load(open(C/'lean_workbook.json'))):
    records.append((f'Workbook#{i}',r.get('natural_language_statement','')+' '+r.get('formal_statement','')))
for corpus in ('miniF2F','ProofNet','compfiles'):
    root=C/corpus
    for f in root.rglob('*'):
        if f.is_file() and f.suffix in ('.lean','.jsonl'):
            txt=f.read_text(errors='replace')
            if f.suffix=='.jsonl':
                for n,l in enumerate(txt.splitlines()): records.append((f'{corpus}/{f.relative_to(root)}:{n+1}',l))
            else:
                for i,chunk in enumerate(re.split(r'(?=\b(?:theorem|lemma|example)\s)',txt)): records.append((f'{corpus}/{f.relative_to(root)}#{i}',chunk[:4000]))
for root,tag in [(D/'Mathlib','Mathlib'),(B/'LeanMathProofs','Prior'),(B/'Errata','PriorErrata')]:
    for f in root.rglob('*.lean'):
        txt=f.read_text(errors='replace')
        for i,chunk in enumerate(re.split(r'(?=\b(?:theorem|lemma|example)\s)',txt)): records.append((f'{tag}/{f.relative_to(root)}#{i}',chunk[:4000]))
for r in csv.DictReader(open(B/'CATALOG.csv',encoding='utf-8-sig')):
    records.append(('PriorCatalog/'+r['module'], ' '.join(str(v) for v in r.values())))
print('Actual total record count',len(records),flush=True)
anchors={
'Hamilton2021Q4':['rectangle','sqrt 3','sqrt3','sqrt {3}'],
'Hamilton2021Q5':['x - z','x-z','x−z'],
'Hamilton2022Q1':['360','polygon'],
'Hamilton2022Q2':['tetrahedr','pyramid','a+b+c','a + b + c'],
'Hamilton2022Q4':['median','116','58'],
'Hamilton2022Q5':['tangent','sqrt 5','sqrt5','sqrt{5}'],
'Hamilton2022Q6':['robot','route','signed binary'],
'Hamilton2023Q1':['2023'],
'Hamilton2023Q2':['percent','0.003','a-b','a - b'],
'Hamilton2023Q4':['parallelogram','pq','pr'],
'Hamilton2024Q1':['cycling','cyclist','speed'],
'Hamilton2024Q3':['group','11 * c','11*c'],
'Hamilton2024Q5':['erase','board'],
'Cayley2022Q2':['palindrom','100001'],
'Cayley2022Q6':['tower','stone'],
'Cayley2023Q1':['1395','odd digit','odd decimal'],
'Cayley2023Q3':['2856','2999','8562'],
'Cayley2023Q4':['rectangle','2 / n','2/n'],
'Cayley2023Q6':['yellow','blue','disc'],
'Maclaurin2022Q1':['water','105-','105 -'],
'Maclaurin2022Q3':['triangle','2 * b','2*b'],
'Maclaurin2023Q1':['plank','wall','ladder'],
'Maclaurin2023Q3':['semicircle','semi.circle'],
'Maclaurin2023Q4':['bead','geometric progression','225'],
'Maclaurin2023Q5':['4x4','4 by 4','4 × 4','four by four','4\\times4'],
'Maclaurin2023Q6':['m*n+1','m * n + 1','m n + 1','mn+1','mn + 1']
}
# Source identifiers and distinctive literal anchor prefilters speed declaration-level screening.
records=[(label,t,t.lower()) for label,t in records]
for name, groups in patterns.items():
    prefix=name.split('Q')[0][:-4].lower(); num=name.split('Q')[1]
    src=re.compile(prefix+r'[^\n]{0,30}'+name.split('Q')[0][-4:]+r'[^\n]{0,20}(?:q(?:uestion)?[ :]*|p(?:roblem)?[ :]*|[HCM])'+num+r'\b',re.I)
    hits=[]
    for label,t,tl in records:
        if (prefix in tl and src.search(t)) or (any(a in tl for a in anchors[name]) and any(all(p.search(t) for p in reversed(g)) for g in groups)):
            hits.append((label,' '.join(t.strip().split())[:500]))
    print(name,len(hits),flush=True)
    for label,t in hits: print(' ',label)
