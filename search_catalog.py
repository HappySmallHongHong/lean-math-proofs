#!/usr/bin/env python3
"""Search the current numeric register plus source and exclusion evidence."""
import csv,re,argparse,unicodedata
from pathlib import Path
root=Path(__file__).resolve().parent;p=argparse.ArgumentParser();p.add_argument('terms',nargs='+');p.add_argument('--limit',type=int,default=30);a=p.parse_args()
norm=lambda s:unicodedata.normalize('NFKC',s).casefold()
terms=[norm(s) for s in a.terms];match=lambda s:all(q in norm(s) for q in terms)
with (root/'CATALOG.csv').open(encoding='utf-8-sig',newline='') as f:rows=list(csv.DictReader(f))
hits=[r for r in rows if match(' '.join(r.values()))];print('Catalogue matches:',len(hits))
for r in hits[:a.limit]:print(r['number'],r['module'],r['counted'],r['lean_path'],r['formal_target'][:220])
docs=[]
for file in (root/'Evidence').rglob('*'):
 if file.is_file() and file.suffix in ('.md','.csv'):
  for i,l in enumerate(file.read_text(errors='replace').splitlines(),1):
   if match(l):docs.append((file.relative_to(root),i,l[:220]))
print('Evidence matches:',len(docs))
for f,i,l in docs[:a.limit]:print(f'{f}:{i}: {l}')
print('Literal search is a first pass, not proof of global novelty.')
