"""A connected completion stays inside the allowed component and alternates colours."""
from search import closure

def decide(job, seconds, work, tools, pack):
    p=job["path"]
    pins=set(p)
    allowed=closure.degree_model.possibilities(9,pins)
    odd=sum(v.bit_count()%2 for v in allowed)
    capacity=min(len(allowed),2*min(odd,len(allowed)-odd)+1)
    if capacity<=job["target"]:
        return dict(**{k:v for k,v in job.items() if k!="path"},status="capacity",possible=len(allowed),
                    odd=odd,edge_upper=capacity-1)
    return closure.decision(job,seconds,work,tools,pack)
