"""Light words of the bank snakes as fibre-move letters 0-3 (light axes relabelled by first use)."""
import collections
from load import bank
from stats import trans
def word(s):
    t=trans(s); c=collections.Counter(t)
    light=sorted(range(9),key=lambda i:c.get(i,0))[:4]
    lt=[x for x in t if x in light]; lab={}
    return ''.join(str(lab.setdefault(x,len(lab))) for x in lt)
if __name__=="__main__":
    W=collections.OrderedDict()
    for i,s in enumerate(bank()[:127]): W.setdefault(word(s),i)
    for w,i in W.items(): print(w,i)
