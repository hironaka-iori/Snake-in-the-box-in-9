"""Try every interval, mask, exterior release and three mutually induced connections on inverse donors."""
from pathlib import Path
import gzip,json,sys
HERE=Path(__file__).resolve().parent
ROUND314=HERE.parents[1]/'314-releasing-an-arm-vertex'
sys.path.insert(0,str(ROUND314/'search'))
from three import search

def records(bank):
    filename={'new-even':'near190-0-3958','new-eight':'eight98-0-2','new-odd':'records-0-743'}[bank]
    decoder=json.JSONDecoder()
    with gzip.open(ROUND314/'inverse'/(filename+'-donors.json.gz'),'rt',encoding='ascii') as stream:
        buffer=''
        while True:
            chunk=stream.read(65536)
            buffer=(buffer+chunk).lstrip('[, \t\n\r')
            while buffer and buffer[0]!=']':
                try:record,last=decoder.raw_decode(buffer)
                except json.JSONDecodeError:break
                yield record
                buffer=buffer[last:].lstrip(', \t\n\r')
            if not chunk:
                assert buffer.strip()==']'
                break

def new_donors(bank,start,stop):
    lengths=[len(r['donor']) for r in records(bank)]
    order=sorted(range(len(lengths)),key=lengths.__getitem__,reverse=True)[start:stop]
    select=set(order)
    chosen={i:r['donor'] for i,r in enumerate(records(bank)) if i in select}
    return [chosen[i] for i in order]

if __name__=='__main__':
    bank,start,stop,mode=sys.argv[1:]
    start,stop=int(start),int(stop)
    paths=new_donors(bank,start,stop)
    n=8 if bank=='new-eight' else 9
    search(bank,start,mode,n,paths,99 if n==8 else 192,HERE)
