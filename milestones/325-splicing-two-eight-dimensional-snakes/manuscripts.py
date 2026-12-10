"""Verify the official PDFs against their build reports and record the new sections."""
from hashlib import sha256
import json
from pathlib import Path
import re
from shutil import copyfile
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
OFFICIAL=Path('D:/Codex/2026-10-13/new-chat/outputs')
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
def words(s):
    return ' '.join(re.findall(r'[a-z0-9]+',s.lower()))
report={}
for name in ('snake9_research','snake9_frontier_explanation'):
    source=OFFICIAL/(name+'.tex')
    pdf=OFFICIAL/(name+'.pdf')
    receipt=next(f for f in sorted((HERE/'runs').glob(name+'-*.json'),reverse=True)
                 if json.loads(f.read_bytes()).get('source_sha256')==digest(source))
    build=json.loads(receipt.read_bytes())
    assert build['status']=='pass' and build['references_settled'] and build['pdf_sha256']==digest(pdf)
    assert digest(source)==digest(ROOT/'paper'/source.name)
    dest=ROOT/'paper/pdf'/pdf.name
    copyfile(pdf,dest)
    assert digest(pdf)==digest(dest)
    pages=subprocess.check_output(['pdftotext','-layout','-enc','UTF-8',str(dest),'-']).decode().split('\f')
    pages=[p for p in pages if p.strip()]
    assert len(pages)==build['pages']
    normal=[words(p) for p in pages]
    anchors=({'returns':'fix one of the five', 'grafts':'for the last 91 edges of donor 59', 'two_parents':'deleting from two optimal',
              'outside':'outside the two placed copies'} if name=='snake9_research' else
             {'returns':'select 91 consecutive edges','grafts':'the last 91 edges of donor 59','two_parents':'the longest snake obtainable',
              'outside':'outside any two copies'})
    index={}
    for key,term in anchors.items():
        matches=[i+1 for i,p in enumerate(normal) if term in p and i>(200 if name=='snake9_research' else 40)]
        if matches:index[key]=matches
    report[name]=dict(pages=len(pages),official_source_and_pdf_match=True,source_sha256=digest(source),
                      pdf_sha256=digest(dest),compiler_passes=len(build['passes']),references_settled=True,
                      guarded_receipt=receipt.relative_to(HERE).as_posix(),section_pages=index)
(HERE/'manuscripts.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n')
for k,r in report.items():print(k,r['pages'],r['section_pages'])
