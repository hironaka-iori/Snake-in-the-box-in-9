"""Find whether either alternating set of anchors permits a different liftable order at all."""
from anchors import HERE,batches,focus,fixed
import json
q=focus()
def job(off,t):
    return (f"rigidity-{off}-{t}",q,0,9,fixed(len(q),2,off),t,1)
if __name__=="__main__":
    batches(HERE,[job(off,len(q)-1) for off in (0,1)],15)
    for off in (0,1):
        read=lambda:json.loads((HERE/"decisions.json").read_bytes())
        row=read()[job(off,len(q)-1)[0]]
        if row["status"]!="witness":continue
        low=row["length"];high=187
        while low<high:
            t=(low+high+1)//2
            batches(HERE,[job(off,t)],25);row=read()[job(off,t)[0]]
            if row["status"]=="excluded":high=t-1
            elif row["status"]=="witness":low=row["length"]
            else:break
        print("changed interval",off,low,high)
