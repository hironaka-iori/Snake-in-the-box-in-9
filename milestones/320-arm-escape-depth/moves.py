"""Represent each reachable canonical transition word by its parent and the actual move."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryFile
import gzip,json,sys
HERE=Path(__file__).resolve().parent
def varint(x):
    out=bytearray()
    while x>=128:
        out.append((x%128)|128);x//=128
    out.append(x);return out
def pack(path):
    digest=sha256();howmany=0;last=-1
    with gzip.open(path,'rb') as source, open(path.with_suffix('').with_suffix('.moves.gz'),'wb') as raw:
        with gzip.GzipFile(fileobj=raw,mode='wb',compresslevel=6,mtime=0) as out:
            out.write(b'Q9M1')
            for i,line in enumerate(source):
                p,m,w=line.split();parent=int(p);digest.update(w+b'\n');howmany+=1
                if parent<0:
                    out.write(b's'+bytes([len(w)])+w);continue
                a=m[:1]
                if a==b't':data=bytes([int(m[1:])])
                elif a==b'e':side,axis=map(int,m[1:].split(b','));data=bytes([2+side*9+axis])
                elif a==b'p':
                    cut,mask=map(int,m[1:].split(b','));data=bytes([20,cut])+varint(mask)
                else:raise ValueError(m)
                # Most consecutive children share a parent, so repeat offsets cost one byte.
                d=parent-last;v=d*2 if d>=0 else -d*2-1
                out.write(data+varint(v));last=parent
    return dict(words=howmany,words_sha256=digest.hexdigest())
def unpack(path,out,with_moves=False):
    # Store fixed-width transition strings on disk to allow random access to parents.
    def readnum(f):
        value=0;shift=0
        while True:
            a=f.read(1)[0];value|=(a&127)<<shift
            if a<128:return value
            shift+=7
    def normal(s):
        order=bytes(dict.fromkeys(s))
        return s.translate(bytes.maketrans(order,b'abcdefghi'[:len(order)]))
    last=-1;count=0;digest=sha256()
    with gzip.open(path,'rb') as f,TemporaryFile() as db:
        assert f.read(4)==b'Q9M1'
        while byte:=f.read(1):
            tag=byte[0]
            if tag==ord('s'):
                word=f.read(f.read(1)[0])
                parent=-1;move='seed'
            else:
                if tag==20:
                    cut=f.read(1)[0];mask=readnum(f)
                v=readnum(f);last+=((v//2) if v%2==0 else -(v//2+1))
                parent=last
                db.seek(193*last);s=db.read(193).rstrip(b'\0')
                if tag<2:
                    w=(s[1:] if tag==0 else s[:-1]);move=f't{tag}'
                elif tag<20:
                    side,axis=divmod(tag-2,9);b=bytes([97+axis]);w=s+b if side else b+s
                    move=f'e{side},{axis}'
                else:
                    axes=[i for i in range(9) if mask&(1<<i)]
                    a=bytes(i+97 for i in axes);w=s[:cut]+s[cut:].translate(bytes.maketrans(a,a[::-1]))
                    move=f'p{cut},{mask}'
                word=min(normal(w),normal(w[::-1]))
            db.seek(193*count);db.write(word.ljust(193,b'\0'));count+=1;digest.update(word+b'\n')
            if out:
                if with_moves:out.write(f'{parent} {move} '.encode('ascii'))
                out.write(word+(b'\r\n' if with_moves else b'\n'))
    return dict(words=count,words_sha256=digest.hexdigest())
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='pack':
        for name in sys.argv[2:]:
            path=HERE/name;report=pack(path);print(name,report,flush=True)
            path.with_suffix('').with_suffix('.digest.json').write_text(json.dumps(report)+'\n')
    elif cmd=='unpack':
        path=HERE/sys.argv[2]
        with open(sys.argv[3],'wb') as out:print(unpack(path,out))
    elif cmd=='restore-ledger':
        path=HERE/sys.argv[2]
        with gzip.open(sys.argv[3],'wb') as out:print(unpack(path,out,True))
    else:
        for name in sys.argv[2:]:
            path=HERE/name;got=unpack(path,None)
            assert got==json.loads(path.with_suffix('').with_suffix('.digest.json').read_bytes())
            print(name,got,flush=True)
