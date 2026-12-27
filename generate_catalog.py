#!/usr/bin/env python3
"""Regenerate the cumulative catalogue from checked source files + repository documentation."""
import argparse,csv,hashlib,re,collections,io
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('repo', type=Path, nargs='?', default=Path('.'))
p.add_argument('--output',type=Path)
p.add_argument('--check', action='store_true',help='Check exact catalogue bytes and repository coverage without writing')
args=p.parse_args(); root=args.repo.resolve(); out=args.output or root/'CATALOG.csv'
exclude={'Austrian2023PreliminaryP1','MarghidanuPowerMonotonicity'}
url_re=r'https?://[^\s<>\])"\x60]+'
def urls(s):return list(dict.fromkeys(x.rstrip('.,;') for x in re.findall(url_re,s)))
def clean(s):return re.sub(r'\s+',' ',s).strip(' *#-')
def group(s):
 if 'Replacement' in s or '补位' in s:return 'replacement'
 if re.search(r'axiom|公理',s,re.I):return 'axiom study'
 if re.search(r'journal|期刊',s,re.I):return 'journal proposition'
 if re.search(r'number|数论|geometry|几何|contest|competition|题|组合|sequences|数列|inequalit',s,re.I):return 'competition/problem'
 return 'unclassified'
recovered_sources={}; recovered_targets={}
source_sidecar=root/'HistoricalAudit/legacy-mapping.csv'
if source_sidecar.exists():
 with source_sidecar.open(encoding='utf-8-sig',newline='') as handle:
  for line,row in enumerate(csv.DictReader(handle),2):
   key=row['module']; assert key not in recovered_sources
   recovered_sources[key]=(line,row)
target_sidecar=root/'HistoricalAudit/formal-targets.csv'
if target_sidecar.exists():
 with target_sidecar.open(encoding='utf-8-sig',newline='') as handle:
  for row in csv.DictReader(handle):
   key=row['module']; assert key not in recovered_targets
   recovered_targets[key]=row['formal_target']
rows=[]
for f in sorted((root/'LeanMathProofs').rglob('*.lean')):
 rel=f.relative_to(root).as_posix(); batch=f.parent.name if f.parent.name.startswith('Batch') else 'Batch01'; name=f.stem
 s=f.read_text()
 index=(root/batch/'README.md') if batch!='Batch01' else root/'README.md'
 verify=(root/batch/'VERIFICATION.txt') if batch!='Batch01' else root/'VERIFICATION.txt'
 indexlines=index.read_text().splitlines()
 heading=''; kind='unclassified'; title=''; indexline=0
 for i,line in enumerate(indexlines,1):
  if line.startswith('#'):heading=line
  if re.search(r'\]\([^)]*(?:/)'+re.escape(name)+r'\.lean\)',line) and (line.startswith('- ') or line.startswith('| ')):
   kind=group(heading);indexline=i
   if batch=='Batch01':
    kind='competition/problem'; title=clean(line.split('|')[-2]); break
   if kind!='unclassified':break
 if name in ('COMC2026C4b',):kind='replacement'
 if kind=='unclassified' and batch!='Batch01':
  # The source-document filename supplies the category if the index differs in format.
  pass
 header=s.split('namespace',1)[0]
 hdr=clean(re.sub(r'/-!?|-/|^import .*?$|https?://\S+','',header,flags=re.M))
 refs=[]; exact=[]; source_urls=urls(header); source_label=''; result=''
 docs=[root/'SOURCES.md'] if batch=='Batch01' else sorted((root/batch).glob('*source*.md'))
 for d in docs:
  t=d.read_text().splitlines(); matches=[]
  for i,l in enumerate(t):
   if not re.search(r'(?<![\w])'+re.escape(name)+r'(?:\.lean)?(?![\w])',l):continue
   # prioritize explicit table rows and named sections.
   if l.lstrip().startswith('|'):
    cells=[c.strip() for c in l.strip().strip('|').split('|')]
    if not cells or not re.match(r'^(?:\[)?\x60?'+re.escape(name)+r'(?:\.lean)?(?![\w])',cells[0]):continue
    block=l; label=cells[1] if len(cells)>1 else ''; desc=cells[2] if len(cells)>2 else ''
   elif l.startswith('#') or re.match(r'^(?:\d+\.\s*|[-*]\s*)\x60?'+re.escape(name)+r'(?:\.lean)?\x60?\s*[:—-]',l):
    if not l.startswith('#'):
     block=l; label=l; desc=''
     matches.append((i,block,label,desc));continue
    j=next((j for j in range(i+1,len(t)) if t[j].startswith('#')), min(len(t),i+35))
    block='\n'.join(t[i:j]); label=clean(l); desc=''
   else:continue
   matches.append((i,block,label,desc))
  for i,block,label,desc in matches:
   exact.append(f'{d.relative_to(root).as_posix()}#L{i+1}')
   if label and not source_label:source_label=clean(label)
   if desc and not result:result=clean(desc)
   if block.startswith('|') or block==label:source_urls+=urls(label)
   elif name=='Crux5169':source_urls+=urls(block.split('Complete question')[0])
   else:
    # Source-specific sections can include competing prior-art URLs; restrict to source labels.
    src_lines=[l for l in block.splitlines() if re.search(r'primary source|\*\*source|题源|原文|source:',l,re.I)]
    source_urls+=urls('\n'.join(src_lines))
   if kind=='unclassified':
    k=d.name.lower()
    if 'axiom' in k:kind='axiom study'
    elif any(y in k for y in ['discrete','analysis','journal']):kind='journal proposition'
    elif any(y in k for y in ['geometry','number']):kind='competition/problem'
 if not source_urls and re.match(r'(Fryer|Galois|Hypatia)\d{4}',name):
  prefix=re.match(r'(Fryer|Galois|Hypatia)\d{4}',name).group(0)
  for d in docs:
   for line in d.read_text().splitlines():
    if line.startswith('| '+prefix) and not line.startswith('| '+name+' '):
     cs=line.strip('|').split('|')
     if len(cs)>1 and urls(cs[1]):source_urls+=urls(cs[1]);break
 if name=='Crux5169' and not source_urls:
  d=root/'Batch04/replacement-sources.md'; source_urls+=urls(d.read_text().split('Complete question')[0])
  source_label='Crux Mathematicorum 52(7) p.346 Problem 5169';exact.append('Batch04/replacement-sources.md#L1')
 if name=='COMC2026C4b':kind='replacement'
 if name=='Crux5169':kind='replacement'
 if name in recovered_sources:
  auditline,auditrow=recovered_sources[name]
  assert auditrow['batch']==batch
  if not source_label:source_label=auditrow['source_label_recovered']
  if not result:result=auditrow['exact_scope']
  if not exact:exact.append(f'HistoricalAudit/legacy-mapping.csv#L{auditline}')
  source_urls+=urls(auditrow['source_urls_as_recorded'])
 if not result and name in recovered_targets:result=recovered_targets[name]
 if not exact:
  refs=[f'{index.relative_to(root).as_posix()}'+(f'#L{indexline}' if indexline else '')]
  # only exact index pointer rather than guessing a source
 if not title:title=hdr.split('Public screening')[0][:300] if hdr else name
 vr=verify.read_text(); sha=hashlib.sha256(f.read_bytes()).hexdigest()
 # current digest record + links to historical verification; distinguish whether historical SHA matches
 audited='; '.join(re.findall(r'^#print axioms\s+([^\n]+)',s,re.M))
 rows.append({'batch':batch,'category':kind,'module':name,'description':title,'source_label':source_label,'source_urls':' ; '.join(dict.fromkeys(source_urls)),'formal_target':result,'source_records':' ; '.join(dict.fromkeys(exact or refs)),
 'lean_path':rel,'verification_record':verify.relative_to(root).as_posix(),'proof_status':'verified in batch record','sha256':sha,'historical_sha_match':'yes' if sha in vr else 'not recorded or format differs','counted':'no - historical overlap' if name in exclude else 'yes - bounded public screening','public_screen_record':f'{index.relative_to(root).as_posix()}','audited_declarations':audited})
# uniqueness by source path and module name, not proof of semantic nonduplication
assert len({r['lean_path'] for r in rows})==len(rows)
dups=[k for k,v in collections.Counter(r['module'].casefold() for r in rows).items() if v>1]
assert not dups,dups
root_imports={l.split()[1] for l in (root/'LeanMathProofs.lean').read_text().splitlines() if l.startswith('import LeanMathProofs.')}
expected_imports={r['lean_path'][:-5].replace('/','.') for r in rows}
assert root_imports==expected_imports, (root_imports-expected_imports,expected_imports-root_imports)
assert all(r['historical_sha_match']=='yes' for r in rows), [r['module'] for r in rows if r['historical_sha_match']!='yes']
assert all(r['source_urls'] for r in rows), [r['module'] for r in rows if not r['source_urls']]
assert all(r['source_label'] and r['formal_target'] for r in rows), [r['module'] for r in rows if not r['source_label'] or not r['formal_target']]
assert all(r['source_records'] and not re.search(r'README.md#L', r['source_records']) for r in rows), [r['module'] for r in rows if not r['source_records'] or re.search(r'README.md#L', r['source_records'])]
buf=io.StringIO(newline='')
w=csv.DictWriter(buf,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
payload=buf.getvalue().encode('utf-8-sig')
if args.check:
 assert out.read_bytes()==payload,'catalogue is out of sync: regenerate before publishing'
 print('catalogue bytes, imports and historical proof SHA match')
else:out.write_bytes(payload)
print('main',len(rows),'counted',sum(r['counted'].startswith('yes') for r in rows),'source URL',sum(bool(r['source_urls']) for r in rows),'direct source record',sum(not re.search(r'README.md#L',r['source_records']) for r in rows),'sha matches',sum(r['historical_sha_match']=='yes' for r in rows))
print('by category',collections.Counter(r['category'] for r in rows))
print('unclassified',[r['module'] for r in rows if r['category']=='unclassified'])
print('missing urls',[r['module'] for r in rows if not r['source_urls']][:70])
print('batch counts',dict(collections.Counter(r['batch'] for r in rows)))
