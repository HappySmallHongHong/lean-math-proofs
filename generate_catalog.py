#!/usr/bin/env python3
"""Check/derive the current numeric catalogue from exact sources and real compiler receipts."""
import argparse,csv,hashlib,io,json,re,collections
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('repo',type=Path,nargs='?',default=Path(__file__).resolve().parent);p.add_argument('--check',action='store_true');a=p.parse_args();root=a.repo.resolve()
sha=lambda b:hashlib.sha256(b).hexdigest()
def readcsv(path):
 with (root/path).open(encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
sources=json.loads((root/'SOURCE_MANIFEST.json').read_text());records=readcsv('SOURCE_RECORDS.csv');logs=readcsv('Verification/MANIFEST.csv')
by_path={r['new_path']:r for r in sources};log_path={r['lean_path']:r for r in logs};assert len(by_path)==len(sources)==len(logs)==len(log_path)
main=[r for r in sources if r['kind']=='main'];assert len(main)==len(records)
assert [int(r['number']) for r in records]==list(range(1,len(records)+1))
assert len({r['namespace'] for r in records})==len(records)
allowed={'propext','Classical.choice','Quot.sound'}
report_total=standard=axiom_free=0
for path,s in by_path.items():
 f=root/path; log=log_path[path];b=f.read_bytes();raw=(root/log['log']).read_bytes()
 assert sha(b)==s['new_sha']==log['source_sha'] and sha(raw)==log['log_sha'] and log['exit']=='0'
 assert re.search(r'^namespace\s+'+re.escape(s['new_ns'])+r'\s*$',b.decode(),re.M)
 assert not re.search(rb'warning:|error:|sorryAx|Lean\.ofReduceBool|declaration uses.*sorry',raw,re.I)
 r=re.findall(r"^'([^\n]+)'\s+(depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",raw.decode(),re.M)
 deps=[{v.strip() for v in q.split(',') if v.strip()} if q else set() for _,_,q in r]
 assert r and all(n.startswith(s['new_ns']+'.') for n,_,_ in r) and all(d<=allowed for d in deps)
 assert len(r)==int(log['reports']) and sum(bool(d) for d in deps)==int(log['standard']) and sum(not d for d in deps)==int(log['axiom_free'])
 assert '; '.join(n for n,_,_ in r)==log['audited_declarations']
 report_total+=len(r);standard+=sum(bool(d) for d in deps);axiom_free+=sum(not d for d in deps)
assert set(by_path)=={x.relative_to(root).as_posix() for group in ['LeanMathProofs','Errata','QualityAudit'] for x in (root/group).rglob('*.lean')}
imports=re.findall(r'^import\s+(\S+)',(root/'LeanMathProofs.lean').read_text(),re.M)
assert len(imports)==len(set(imports))==len(main) and set(imports)=={r['new_path'][:-5].replace('/','.') for r in main}
for r in records:
 src=by_path[r['lean_path']];ver=log_path[r['lean_path']]
 n=int(r['number']);lo=((n-1)//50)*50+1;hi=lo+49;expect=f'LeanMathProofs/Range{lo:04d}_{hi:04d}/N{n:04d}.lean'
 assert r['lean_path']==expect and r['namespace']==src['new_ns'] and r['sha256']==src['new_sha'] and r['verification_record']==ver['log']
 assert r['source_label'] and r['source_urls'].startswith('http') and r['formal_target'] and r['source_records']
 for ref in [*r['source_records'].split(' ; '),r['public_screen_record']]:assert (root/ref.split('#')[0]).is_file(),ref
 r['proof_status']='verified by fresh strict Lean 4.19.0 compiler'
 r['audited_declarations']=ver['audited_declarations'];r['verification_log_sha256']=ver['log_sha']
summary=json.loads((root/'Verification/SUMMARY.json').read_text())
assert summary['all_pass'] and summary['passed']==len(sources) and summary['failed']==0 and summary['aggregate']['exit']==0
assert sha((root/'LeanMathProofs.lean').read_bytes())==summary['aggregate']['source_sha'] and sha((root/'Verification/aggregate.log').read_bytes())==summary['aggregate']['log_sha']
assert (report_total,standard,axiom_free)==(summary['reports'],summary['standard'],summary['axiom_free'])
out=io.StringIO(newline='');w=csv.DictWriter(out,fieldnames=list(records[0]));w.writeheader();w.writerows(records);data=out.getvalue().encode('utf-8')
if a.check:assert (root/'CATALOG.csv').read_bytes()==data
else:(root/'CATALOG.csv').write_bytes(data)
count=sum(r['counted'].startswith('yes') for r in records)
assert count==sum(not r["counted"].startswith("no") for r in records)
print('PASS numbered source, catalog, aggregate and fresh log SHA:',len(records),'main',count,'qualifying',len(sources)-len(records),'separate, reports',report_total,standard,axiom_free)
