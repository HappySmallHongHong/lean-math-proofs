import csv, hashlib, io, re, zipfile, pathlib, collections, json, sys
archive=pathlib.Path(sys.argv[1]); output=pathlib.Path(sys.argv[2]); z=zipfile.ZipFile(archive)
def strip_comments(s):
    i=0; depth=0; out=[]; string=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i): depth+=1;i+=2;continue
            if s.startswith('-/',i): depth-=1;i+=2;continue
            out.append('\n' if s[i]=='\n' else ' ');i+=1;continue
        if not string and s.startswith('/-',i): depth=1;i+=2;out.append(' ');continue
        if not string and s.startswith('--',i):
            j=s.find('\n',i); i=len(s) if j<0 else j;continue
        c=s[i];out.append(c)
        if string and c=='\\' and i+1<len(s): i+=1;out.append(s[i])
        elif c=='"':string=not string
        i+=1
    return ''.join(out)
cat={r['lean_path']:r for r in csv.DictReader(io.StringIO(z.read('CATALOG.csv').decode('utf-8-sig')))}
rows=[]
for p in sorted(z.namelist()):
    if not p.endswith('.lean') or not p.startswith(('LeanMathProofs/','Errata/')):continue
    b=z.read(p); s=strip_comments(b.decode()); ns=re.search(r'^\s*namespace\s+([\w.]+)',s,re.M); c=cat.get(p,{})
    ds=re.findall(r'^\s*(?:(?:private|protected|noncomputable|local)\s+)*(?:theorem|lemma|def|example)\s+([\w\']+)',s,re.M)
    ws=[d for d in ds if re.search(r'witness|example|attain|feasib|nonvacu|exist|nonempty|counterexample|model|concrete',d,re.I)]
    row=dict(path=p,batch=c.get('batch','Errata'),module=pathlib.Path(p).stem,sha256=hashlib.sha256(b).hexdigest(),catalog_hash_match=(hashlib.sha256(b).hexdigest()==c.get('sha256')) if c else '',namespace=ns[1] if ns else '',declarations=len(ds),audit_markers=len(re.findall(r'#print\s+axioms\b',s)),witness_model_names=';'.join(ws),direct_false_hypothesis=bool(re.search(r'\(\s*\w+\s*:\s*False\s*\)',s)),false_conclusion=bool(re.search(r':\s*False\s*:=',s)),division_signal=bool(re.search(r'(?<![\w/])/\s*[^\s/]',s)),sqrt_log_rpow_signal=bool(re.search(r'\b(?:sqrt|log|rpow)\b',s)),arrow_hypothesis_signal=bool(re.search(r'\([^()\n]*:[^()\n]*→[^()\n]*\)',s)),geometry_signal=bool(re.search(r'\b(?:geometry|triangle|circle|tangent|radius|distance)\b',s,re.I)),placeholder_tokens=';'.join(sorted(set(re.findall(r'\b(?:sorry|admit|native_decide|axiom)\b',s)))),scope=c.get('formal_target',''))
    rows.append(row)
counts=collections.Counter(r['namespace'] for r in rows if r['namespace'])
for r in rows:r['namespace_reused']=counts[r['namespace']]>1
with (output/'inventory.csv').open('w') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
main=[r for r in rows if r['path'].startswith('LeanMathProofs/')];err=[r for r in rows if r['path'].startswith('Errata/')]
summary={'archive_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),'main':len(main),'errata':len(err),'main_catalog_hash_matches':sum(r['catalog_hash_match'] is True for r in main),'signals_main':{k:sum(bool(r[k]) for r in main) for k in ('direct_false_hypothesis','false_conclusion','division_signal','sqrt_log_rpow_signal','arrow_hypothesis_signal','geometry_signal','placeholder_tokens','witness_model_names')},'namespace_missing':[r['path'] for r in rows if not r['namespace']],'namespace_reused':{n:[r['path'] for r in rows if r['namespace']==n] for n,v in counts.items() if v>1},'false_conclusion_paths':[r['path'] for r in main if r['false_conclusion']]}
(output/'inventory_summary.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary,indent=2))
