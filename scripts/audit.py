"""Offline archive audit and online dependency gate (Python 3, stdlib only)."""
import hashlib, json, pathlib, re, subprocess, sys
ROOT=pathlib.Path(__file__).resolve().parents[1]
ALLOW={'propext','Classical.choice','Quot.sound'}
APN=['sidon_pairSums_no_period','graph_sidon','gamma_mem_binary','apn_gamma_no_linear_structure','apn_binary_vectors_no_linear_structure']
CLASS=['sidon_pairSums_no_period','sidon_period_card_power_four','sidon_pairSums_period_classification','sidon_four_exception']
def require(condition,message):
    if not condition: raise SystemExit('FAIL: '+message)
def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def inputs():
    for n,h in json.loads((ROOT/'verification-lock.json').read_text()).items():
        require(digest(ROOT/n)==h,'input bytes changed: '+n)
    print('PASS: input hashes')
def reports(path,names):
    t=path.read_text(encoding='utf-8-sig')
    t=re.sub(r'\x1b\[[0-?]*[ -/]*[@-~]','',t)
    require(not re.search(r'\berror:|sorryAx|uses\s+[`\']?sorry',t,re.I),str(path)+' error or proof hole')
    for n in names:
        pre=re.escape("'APNLean."+n+"'")
        ms=re.findall(pre+r' depends on axioms:\s*\[([^\]]*)\]',t,re.S)
        empty=re.search(pre+r' does not depend on any axioms',t)
        require(bool(ms or empty),'missing report '+n)
        for m in ms:
            require({x.strip() for x in m.split(',') if x.strip()} <= ALLOW,'extra axiom '+n)
        print('PASS: '+n)
def audit_logs(folder):
    require((folder/'lake-manifest.json').read_bytes()==(ROOT/'lake-manifest.json').read_bytes(),'manifest changed')
    require((folder/'mathlib-commit.txt').read_text().strip()=='0c200c9b54fe785fbaeea52be8f47c60245788bc','Mathlib revision')
    v=(folder/'lean-version.txt').read_text()
    require('4.37.0-rc2' in v and '97c12b4b3a30da846df0acb6ea9bedffa21428ea' in v,'Lean version/commit')
    reports(folder/'lean.log',APN)
    reports(folder/'classification.log',CLASS)
    t=(folder/'build.log').read_text()
    require('Build completed successfully' in t and not re.search(r'\berror:|sorryAx',t,re.I),'build summary')
    print('PASS: archive/live log checks (not a kernel run by this script)')
def revisions():
    inputs()
    data=json.loads((ROOT/'lake-manifest.json').read_text())
    for pkg in data['packages']:
        rev=subprocess.check_output(['git','-C',str(ROOT/data['packagesDir']/pkg['name']),'rev-parse','HEAD'],text=True).strip()
        require(rev==pkg['rev'],'dependency revision '+pkg['name'])
        print('PASS: '+pkg['name']+' '+rev)
if __name__=='__main__':
    inputs()
    mode=sys.argv[1] if len(sys.argv)>1 else 'archive'
    if mode=='archive':
        for d in sorted((ROOT/'evidence').glob('run-*')): audit_logs(d)
        files=['classification.log','lean.log','lake-manifest.json','lean-version.txt','mathlib-commit.txt']
        for f in files:
            for run in ('run-02','run-03'):
                require((ROOT/'evidence/run-01'/f).read_bytes()==(ROOT/'evidence'/run/f).read_bytes(),'archive mismatch '+run+'/'+f)
        print('PASS: five archived files byte-identical across three runs; build logs checked separately')
    elif mode=='deps': revisions()
    elif mode=='live': audit_logs(ROOT/'logs')
    elif mode!='inputs': raise SystemExit('Usage: audit.py [archive|inputs|deps|live]')
