#!/usr/bin/env python3
"""Generate the topic index without adding an alternate numbering system."""
import argparse,csv,io,collections,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('repo',type=Path,nargs='?',default=Path(__file__).resolve().parent);p.add_argument('--check',action='store_true');a=p.parse_args();root=a.repo.resolve()
with (root/'CATALOG.csv').open(encoding='utf-8-sig',newline='') as f:rows=list(csv.DictReader(f))
FIELDS={'number-algebra':('数论与初等代数','Number theory & elementary algebra'),'analysis-inequalities':('数学分析与不等式','Analysis & inequalities'),'geometry-topology':('几何、度量与拓扑','Geometry, metric spaces & topology'),'discrete-combinatorics':('离散数学、组合与图论','Discrete mathematics, combinatorics & graph theory'),'algebra-structures':('抽象代数、序与格','Abstract algebra, orders & lattices'),'probability-statistics':('概率、统计与不确定性','Probability, statistics & uncertainty'),'decision-economics':('决策、经济与社会数学','Decision, economics & social mathematics'),'logic-information':('逻辑、信息与计算','Logic, information & computation')}
TYPES={'competition/problem':'竞赛与公开题单 / Competition problems','journal proposition':'期刊与论文命题 / Journal propositions','axiom study':'专门公理体系专题 / Axiomatic studies','replacement':'复查补位 / Screening replacements'}
assert set(r['primary_field'] for r in rows)<=set(FIELDS)
def esc(s):return re.sub(r'\s+',' ',s).strip().replace('|','\\|').replace('[','⟦').replace(']','⟧')
def row(r):
 n=int(r['number']);return f'| {n} | [{r["module"]}](../{r["lean_path"]}) | {esc(r["formal_target"])[:180]} | [source](../Sources/{Path(r["lean_path"]).parent.name}.md#n{n:04d}) | [log](../{r["verification_record"]}) | {"✓" if r["counted"].startswith("yes") else "excluded"} |\n'
out={}
header=['# 按主题浏览 / Subject navigation','','统一使用唯一连续编号，主题只用于分类，不重复计数。','',f'{len(rows)} checked main modules · {sum(r["counted"].startswith("yes") for r in rows)} qualifying.','','| Field | Modules | Qualifying |','|---|---:|---:|']
for field,(zh,en) in FIELDS.items():
 rs=[r for r in rows if r['primary_field']==field]
 header.append(f'| [{zh} / {en}]({field}.md) | {len(rs)} | {sum(r["counted"].startswith("yes") for r in rs)} |')
 s=f'# {zh} / {en}\n\n[All topics](README.md) · [Numbered directory](../编号目录.md)\n'
 for ty,label in TYPES.items():
  sub=[r for r in rs if r['category']==ty]
  if sub:s+=f'\n## {label} ({len(sub)})\n\n| No. | Module | Formal target | Source | Log | Counted |\n|---:|---|---|---|---|---|\n'+''.join(row(r) for r in sub)
 out[field+'.md']=s
header+=['','[按连续编号](../编号目录.md) · [按来源类型](by-source.md) · [完整清单](../CATALOG.csv) · [勘误](../Errata/README.md)','']
out['README.md']='\n'.join(header)
s='# By source type / 按来源类型\n\n[Numbered directory](../编号目录.md)\n'
for ty,label in TYPES.items():
 rs=[r for r in rows if r['category']==ty];s+=f'\n## {label} ({len(rs)})\n\n| No. | Module | Formal target | Source | Log | Counted |\n|---:|---|---|---|---|---|\n'+''.join(row(r) for r in rs)
out['by-source.md']=s
buf=io.StringIO(newline='');w=csv.writer(buf);w.writerow(['number','module','primary_field','field_zh','field_en','source_type','lean_path','counted','sha256'])
for r in rows:w.writerow([r['number'],r['module'],r['primary_field'],*FIELDS[r['primary_field']],r['category'],r['lean_path'],r['counted'],r['sha256']])
out['TOPICS.csv']=buf.getvalue()
dest=root/'Topics';assert not (dest/'by-batch.md').exists()
for name,s in out.items():
 f=dest/name
 if a.check:assert f.read_bytes()==s.encode(),name
 else:dest.mkdir(exist_ok=True);f.write_bytes(s.encode())
print('PASS subject index',len(rows),'numeric records',len(out),'files')
