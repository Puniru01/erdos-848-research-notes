"""Split the proof into diagnostic modules; preserve the monolithic submission separately.

Private declarations are exposed only in these diagnostic copies so the next module can
refer to them. A pass here is useful for finding errors, not a full-file verification.
"""
from pathlib import Path
import hashlib
import json
import re

folder=Path(__file__).resolve().parent
workspace=folder.parents[2]
source=workspace/'research-work/erdos-848-checkout/lean/Conjectures/Erdos/P848.lean'
src=source.read_text(encoding='utf8')
out=folder/'modular'
out.mkdir(exist_ok=True)
imports=src[:src.index('\n\n')]
records=[]
def add(part, body, dependencies):
    body=re.sub(r'(?m)^private (?=(?:def|theorem|lemma|abbrev|structure) )','',body)
    name='P848D'+part
    text=('\n'.join('import '+x for x in dependencies)+'\n'+imports+'\n\n' if dependencies else '')+body
    data=text.encode('utf8')
    (out/f'{name}.lean').write_bytes(data)
    records.append(dict(part=part,module=name,dependencies=dependencies,bytes=len(data),sha256=hashlib.sha256(data).hexdigest()))
    return name

base=add('Base',src[:src.index('namespace High1848\n')],[])
names={}
for n,nextn in [('High1','High2848'),('High2','High3848'),('High3','High4848'),('High4','Middle848')]:
    ns=n+'848'
    body=src[src.index(f'namespace {ns}\n'):src.index(f'namespace {nextn}\n')]
    deps=[base]+([names['High1']] if n=='High2' else [names['High3']] if n=='High4' else [])
    names[n]=add(n,body,deps)

middle=src.split('namespace Middle848\n',1)[1].split('\nend Middle848',1)[0]
inner='OMA.P_Erdos848_R1_H2_R1_H1'
body,tail=middle.split(f'\nend {inner}',1)
body=body.split(f'namespace {inner}\n',1)[1]
opens='namespace Middle848\nopen scoped BigOperators Finset Nat.Prime\nnamespace '+inner+'\nopen Finset\n'
matches=list(re.finditer(r'(?m)^(?:(?:set_option [^\n]*\n)+)?(?:private )?(?:lemma|def|theorem|structure|abbrev) ',body))
starts=[0]
for index,m in enumerate(matches):
    nextpos=matches[index+1].start() if index+1<len(matches) else len(body)
    finite='decide +kernel' in body[m.start():nextpos]
    if finite:
        if m.start()>starts[-1]: starts.append(m.start())
        if nextpos<len(body): starts.append(nextpos)
        continue
    if m.start()<starts[-1]: continue
    if body[starts[-1]:m.start()].count('\n')>=350:
        starts.append(m.start())
if starts[-1]!=len(body): starts.append(len(body))
prev=base
for i,(a,b) in enumerate(zip(starts,starts[1:])):
    classical='open scoped Classical\n' if 'open scoped Classical' in body[:a] else ''
    text=opens+classical+body[a:b]+f'\nend {inner}\n'
    if b==len(body): text+=tail
    prev=add(f'Middle{i:02}',text+'\nend Middle848\n',[prev])
names['Middle']=prev

small=src[src.index('namespace Small848\n')+len('namespace Small848\n'):src.index('\nend Small848')]
sections=re.split(r'(?m)^section\n',small)
assert not sections[0].strip()
prev=base
for i,s in enumerate(sections[1:]):
    prev=add(f'Small{i:02}','namespace Small848\nsection\n'+s+'\nend Small848\n',[prev])
names['Small']=prev
add('Final',src[src.index('namespace Erdos848Answer\n'):],list(names.values()))
manifest=dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),scope=__doc__,modules=records)
(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf8')
print('Generated',len(records),'diagnostic modules')
