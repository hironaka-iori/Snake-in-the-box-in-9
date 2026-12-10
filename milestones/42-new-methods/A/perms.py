import sys
from cases import partitions
n=int(sys.argv[1])
for part in partitions(n):
    if all(c==1 for c in part): continue
    perm=[];b=0
    for c in part:
        perm+= [b+(k+1)%c for k in range(c)]; b+=c
    print("_".join(map(str,part)), ",".join(map(str,perm)))
