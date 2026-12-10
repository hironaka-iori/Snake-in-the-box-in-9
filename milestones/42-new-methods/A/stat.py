import json,collections,sys
c=collections.Counter()
for l in open(sys.argv[1]):
    r=json.loads(l); c[r['st']]+=1
    if r['st']=='SAT': print(r['key'],r['K'],r['ok'])
print(c)
