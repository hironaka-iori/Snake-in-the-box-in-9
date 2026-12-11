import sys
def dec(key):
    for k in range(1,40):
        if key>>(3*(k-1))==k:
            return ''.join(str((key>>(3*(k-2-t)))&7) for t in range(k-1))
for line in open(sys.argv[1]):
    a,b=line.split(); print(dec(int(a)) or '-', b)
