"""Regenerate static lexical inventory for numeric source tree (not semantic or kernel validation)."""
import csv,hashlib,re,collections,json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def strip_comments(s):
 i=0;depth=0;out=[];string=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2;continue
   if s.startswith('-/',i):depth-=1;i+=2;continue
   out.append('\n' if s[i]=='\n' else ' ');i+=1;continue
  if not string and s.startswith('/-',i):depth=1;i+=2;out.append(' ');continue
  if not string and s.startswith('--',i):j=s.find('\n',i);i=len(s) if j<0 else j;continue
  c=s[i];out.append(c)
  if string and c=='\\' and i+1<len(s):i+=1;out.append(s[i])
  elif c=='"':string=not string
  i+=1
 return ''.join(out)
manifest=json.loads((root/'SOURCE_MANIFEST.json').read_text())
with (root/'SOURCE_RECORDS.csv').open(encoding='utf-8-sig',newline='') as f:cat={r['lean_path']:r for r in csv.DictReader(f)}
rows=[]
for e in manifest:
 p=e['new_path'];b=(root/p).read_bytes();s=strip_comments(b.decode());ns=re.search(r'^\s*namespace\s+([\w.]+)',s,re.M);c=cat.get(p,{})
 ds=re.findall(r'^\s*(?:(?:private|protected|noncomputable|local)\s+)*(?:theorem|lemma|def|example)\s+([\w\']+)',s,re.M)
 ws=[d for d in ds if re.search(r'witness|example|attain|feasib|nonvacu|exist|nonempty|counterexample|model|concrete',d,re.I)]
 rows.append(dict(number=e['key'],kind=e['kind'],path=p,module=e['display_name'],sha256=hashlib.sha256(b).hexdigest(),source_manifest_hash_match=hashlib.sha256(b).hexdigest()==e['new_sha'],namespace=ns[1] if ns else '',declarations=len(ds),audit_markers=len(re.findall(r'#print\s+axioms\b',s)),witness_model_names=';'.join(ws),direct_false_hypothesis=bool(re.search(r'\(\s*\w+\s*:\s*False\s*\)',s)),false_conclusion=bool(re.search(r':\s*False\s*:=',s)),division_signal=bool(re.search(r'(?<![\w/])/\s*[^\s/]',s)),sqrt_log_rpow_signal=bool(re.search(r'\b(?:sqrt|log|rpow)\b',s)),arrow_hypothesis_signal=bool(re.search(r'\([^()\n]*:[^()\n]*→[^()\n]*\)',s)),geometry_signal=bool(re.search(r'\b(?:geometry|triangle|circle|tangent|radius|distance)\b',s,re.I)),placeholder_tokens=';'.join(sorted(set(re.findall(r'\b(?:sorry|admit|native_decide|axiom)\b',s)))),scope=c.get('formal_target','')))
counts=collections.Counter(r['namespace'] for r in rows if r['namespace'])
for r in rows:r['namespace_reused']=counts[r['namespace']]>1
with (root/'QualityAudit/inventory.csv').open('w',encoding='utf-8',newline='') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
summary={'numbered_sources':len(rows),'by_kind':dict(collections.Counter(r['kind'] for r in rows)),'source_manifest_hash_matches':sum(r['source_manifest_hash_match'] for r in rows),'namespace_missing':[r['path'] for r in rows if not r['namespace']],'namespace_reused':{n:[r['path'] for r in rows if r['namespace']==n] for n,v in counts.items() if v>1},'placeholder_signals':[r['path'] for r in rows if r['placeholder_tokens']]}
(root/'QualityAudit/inventory_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
