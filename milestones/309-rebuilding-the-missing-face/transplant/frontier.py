"""Find the sharp donor overlap for actual connected paths containing the face."""
from argparse import Namespace
from boundary import main as examine
from join import main as assemble
from scan import HERE,load,save

def main():
    low,high=143,155
    conclusions={143:dict(best=load(HERE/"all-143.json")["best"],source="all-143.json"),
                 155:dict(best=-1,source="boundary-records-0-131-155.json")}
    while high>low+1:
        d=(low+high)//2;bn=f"boundary-records-0-131-{d}";res=f"all-{d}"
        if not (HERE/(bn+".json")).exists():examine(Namespace(bank="records",start=0,stop=131,length=d))
        eligible=load(HERE/(bn+".json"))["valid_unions"];best=-1;src=bn
        if eligible:
            if not (HERE/(res+".json")).exists():
                assemble(Namespace(bank="records",name=res,inputs=[bn+".json"],cap=15000000,take=0,harvest=192))
            x=load(HERE/(res+".json"));best=x["best"];src=res
            assert best>=0 or x["capped"]==0
        if best<0:high=d
        else:low=d
        conclusions[d]=dict(best=best,source=src+".json",compatible=eligible)
    save(HERE/"connected-overlap.json",dict(maximum=low,first_impossible=high,comparisons=conclusions))
    print("Exact overlap for a connected path",low,flush=True)
if __name__=="__main__":main()
