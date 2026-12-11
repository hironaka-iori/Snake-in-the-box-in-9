import sys
for line in open(sys.argv[1]):
    H=list(map(int,line.split())); lab={}
    print(''.join(str(lab.setdefault((H[i]^H[i+1]).bit_length()-1,len(lab))) for i in range(len(H)-1)))
