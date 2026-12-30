#!/usr/bin/env python3
"""Deterministic reading index and nested 50-number guide, with real source/log references."""
from pathlib import Path
import argparse,csv,zipfile,io
p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args();root=Path(__file__).resolve().parent
with (root/'CATALOG.csv').open(encoding='utf-8-sig',newline='') as f:rows=list(csv.DictReader(f))
excluded=sum(not r['counted'].startswith('yes') for r in rows)
subject='数学lean形式化证明';flat=[f'# {subject} · 编号目录','',f'共 {len(rows)} 项，每 50 项一组；唯一连续编号。含 {excluded} 个历史排除记录，详见总清单。','', '[首页](README.md) · [主题](Topics/README.md) · [下载编号文件夹](编号文件夹.zip)','']
home=[f'# {subject} · 编号目录','','[首页](../README.md) · [主题](../Topics/README.md)','','| 范围 | 项数 |','|---|---:|']
pages={}
for start in range(0,len(rows),50):
 group=rows[start:start+50];label=f'{start+1}-{start+50}';home.append(f'| [{label}]({label}/) | {len(group)} |')
 flat.extend([f'## {label}','','| 编号 | 模块 | 题源 | 核验 |','|---:|---|---|---|'])
 section=[f'# {subject} · {label}','','[全部编号](../)','','| 编号 | 模块 |','|---:|---|']
 for r in group:
  n=int(r['number']);key=f'N{n:04d}';assert n==start+group.index(r)+1
  f=r['lean_path'];s=f'Sources/{Path(f).parent.name}.md#{key.lower()}';log=r['verification_record']
  flat.append(f'| [{n}]({f}) | {r["module"]} | [来源]({s}) | [日志]({log}) |')
  section.append(f'| [{n}]({n}/) | {r["module"]} |')
  pages[f'{label}/{n}/README.md']=f'# {subject} {n} · {r["module"]}\n\n[Lean](../../../{f}) · [题源](../../../{s}) · [真实核验日志](../../../{log})\n\n状态：{r["counted"]}\n\n[返回{label}](../)\n'
 flat.append('');pages[f'{label}/README.md']='\n'.join(section)+'\n'
pages['README.md']='\n'.join(home)+'\n'
newflat=('\n'.join(flat)+'\n').encode();buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for path,txt in sorted(pages.items()):
  i=zipfile.ZipInfo(f'{subject}/{path}',(2026,12,29,0,0,0));i.compress_type=zipfile.ZIP_DEFLATED;i.external_attr=0o100644<<16;z.writestr(i,txt.encode(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
newzip=buf.getvalue()
if a.check:
 assert (root/'编号目录.md').read_bytes()==newflat
 with zipfile.ZipFile(root/'编号文件夹.zip') as z:
  assert {v.filename:z.read(v) for v in z.infolist() if not v.is_dir()}=={f'{subject}/{k}':v.encode() for k,v in pages.items()}
else:(root/'编号目录.md').write_bytes(newflat);(root/'编号文件夹.zip').write_bytes(newzip)
print('PASS',len(rows),'numeric entries',len(pages),'nested guide pages')
