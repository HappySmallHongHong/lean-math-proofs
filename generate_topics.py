#!/usr/bin/env python3
"""Generate independent, navigable domain/source/batch indexes from CATALOG.csv.
The Lean source path is unchanged; topics are a curated browsing layer.
"""
import argparse,csv,io,re,collections
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');p.add_argument('repo',type=Path,nargs='?',default=Path(__file__).resolve().parent);a=p.parse_args()
ROOT=a.repo.resolve();T=ROOT/'Topics'
FIELDS={
 'number-algebra':('数论与初等代数','Number theory & elementary algebra'),
 'analysis-inequalities':('数学分析与不等式','Analysis & inequalities'),
 'geometry-topology':('几何、度量与拓扑','Geometry, metric spaces & topology'),
 'discrete-combinatorics':('离散数学、组合与图论','Discrete mathematics, combinatorics & graph theory'),
 'algebra-structures':('抽象代数、序与格','Abstract algebra, orders & lattices'),
 'probability-statistics':('概率、统计与不确定性','Probability, statistics & uncertainty'),
 'decision-economics':('决策、经济与社会数学','Decision, economics & social mathematics'),
 'logic-information':('逻辑、信息与计算','Logic, information & computation'),
}
TYPES={'competition/problem':('竞赛与公开题单','Competition problems'),'journal proposition':('期刊与论文命题','Journal propositions'),'axiom study':('专门公理体系专题','Axiomatic framework studies'),'replacement':('复查补位','Screening replacements')}
def readcsv(p):
 with p.open(encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
rows=readcsv(ROOT/'CATALOG.csv')
assert len(rows)==len({r['module'] for r in rows})
overrides={r['module']:r['primary_field'] for r in readcsv(T/'assignments.csv')}
assert len(overrides)==len(readcsv(T/'assignments.csv'))
assert set(overrides)=={r['module'] for r in rows}, 'Update Topics/assignments.csv for added/removed modules before regenerating'
assert set(overrides.values())<=set(FIELDS)
assert all((ROOT/r['lean_path']).is_file() for r in rows)
def escaped(s):
 s=re.sub(r'\[([^\]]+)\]\(https?://[^)]+\)',r'\1',s)
 return re.sub(r'\s+',' ',s).strip().replace('|','\\|').replace('[','⟦').replace(']','⟧')
def source(r):
 u=r['source_urls'].split(' ; ')[0].strip()
 return '[Source]('+u+')' if u.startswith('http') else ''
def target(r):
 s=r['formal_target'] or r['description'] or r['source_label']
 return escaped(s)[:180]+('…' if len(escaped(s))>180 else '')
def kind(r):return TYPES[r['category']][0]
def item(r,field=False):
 x=f"| [{r['module']}](../{r['lean_path']}) | {r['batch']} | {kind(r)} | "
 if field:x+=FIELDS[overrides[r['module']]][0]+' | '
 return x+f"{target(r)} | {source(r)} | {'✓' if r['counted'].startswith('yes') else 'excluded / 历史记录'} |\n"
def table(rs,field=False):
 h='| Module / 模块 | Batch | Type / 类型 | '+('Field / 领域 | ' if field else '')+'Verified scope / 证明范围摘要 | Source | Counted |\n'
 h+='|---|---|---|'+('---|' if field else '')+'---|---|---|\n'
 return h+''.join(item(r,field) for r in rs)
def csvbytes():
 f=io.StringIO(newline='');w=csv.writer(f);w.writerow(['module','primary_field','field_zh','field_en','source_type','batch','lean_path','counted','sha256'])
 for r in sorted(rows,key=lambda x:(overrides[x['module']],x['category'],x['batch'],x['module'])):
  k=overrides[r['module']];w.writerow([r['module'],k,*FIELDS[k],r['category'],r['batch'],r['lean_path'],r['counted'],r['sha256']])
 return f.getvalue()
stats=collections.Counter(overrides.values());typ=collections.Counter(r['category'] for r in rows);counted=sum(r['counted'].startswith('yes') for r in rows)
header=f"# 按数学主题浏览 / Browse mathematics by topic\n\n**{len(rows)} checked modules · {counted} qualifying records · {len(rows)-counted} historical excluded records.** Every module has one primary browsing field; cross-disciplinary results may also be found by type or source. The field is an editorial navigation label, not a mathematical assertion or a research novelty claim.\n\n每个模块指定一个主要浏览领域；交叉主题不重复计数。源码仍按批次存放，Lean imports、已核验 SHA、题源与历史记录不变。\n\n## 1. 按领域 / By field\n\n| 领域 | English | All modules | Qualifying |\n|---|---|---:|---:|\n"
for k,(zh,en) in FIELDS.items():
 rs=[r for r in rows if overrides[r['module']]==k]
 header+=f"| [{zh}]({k}.md) | {en} | {len(rs)} | {sum(r['counted'].startswith('yes') for r in rs)} |\n"
header+='\n## 2. 按来源类型 / By source type\n\n'
for k,(zh,en) in TYPES.items(): header+=f"- [{zh} / {en}](by-source.md#{k.replace('/','-').replace(' ','-')}) — {typ[k]}\n"
header+='\n## 3. 按历次批次 / By batch\n\n[Batch register](by-batch.md) · [Complete master catalogue](../CATALOG.csv) · [Separate source corrections](../Errata/README.md).\n\n## 4. 自动维护 / Maintenance\n\n[Machine-readable taxonomy](TOPICS.csv), [curated field assignments](assignments.csv), [generator](../generate_topics.py). New modules must be assigned exactly once, then run `python3 generate_catalog.py .` and `python3 generate_topics.py .`; verify with `--check`. No source code is moved by this catalogue.\n'
out={'README.md':header,'TOPICS.csv':csvbytes()}
for k,(zh,en) in FIELDS.items():
 rs=[r for r in rows if overrides[r['module']]==k]
 s=f"# {zh} / {en}\n\n[← All topics](README.md) · {len(rs)} modules\n\n"
 for ty,(z,e) in TYPES.items():
  sub=[r for r in rs if r['category']==ty]
  if sub:s+=f"<a id='{ty.replace('/', '-').replace(' ', '-')}'></a>\n\n## {z} / {e} ({len(sub)})\n\n"+table(sorted(sub,key=lambda r:(r['batch'],r['module'])))+'\n'
 out[k+'.md']=s
s='# 按来源类型 / By original source type\n\n[← All topics](README.md)\n'
for ty,(z,e) in TYPES.items():
 rs=[r for r in rows if r['category']==ty]
 s+=f'\n<a id="{ty.replace("/","-").replace(" ","-")}"></a>\n\n## {z} / {e} ({len(rs)})\n\n'
 for k,(zh,en) in FIELDS.items():
  n=sum(overrides[r['module']]==k for r in rs)
  if n:s+=f'- [{zh} / {en}]({k}.md#{ty.replace(chr(47), chr(45)).replace(chr(32), chr(45))}) — {n}\n'
out['by-source.md']=s
s='# 历史批次 / Batch archive\n\n[← All topics](README.md)\n\n| Batch | Modules | Qualifying | Source records | Verification |\n|---|---:|---:|---|---|\n'
for b in sorted(set(r['batch'] for r in rows)):
 rs=[r for r in rows if r['batch']==b]
 prefix=f'../{b}/' if b!='Batch01' else '../'
 s+=f"| {b} | {len(rs)} | {sum(r['counted'].startswith('yes') for r in rs)} | [Index]({prefix}README.md) | [Verification]({prefix}VERIFICATION.txt) |\n"
out['by-batch.md']=s
T.mkdir(exist_ok=True)
for n,s in out.items():
 f=T/n
 if a.check: assert f.read_bytes()==s.encode(),f'Outdated {f}'
 else:f.write_bytes(s.encode())
print(f"{len(rows)} unique primary assignments; {counted} qualifying; {len(out)} generated files; fields: {dict(stats)}")
