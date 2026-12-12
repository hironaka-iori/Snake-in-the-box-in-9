import sys, time, random
sys.path.insert(0, '.')
from repair import repair, is_snake
line = open('../C/q8_95.txt').readline().split(':',1)[1]
seq = [int(t) for t in line.split()]
n = 8; N = len(seq)
assert is_snake(n, seq), 'input'
print('len', N-1)
random.seed(1)
for L in (20, 30, 40):
  for trial in range(6):
    # one interior window + tail window
    a = random.randrange(0, N - L - 20); b = a + L
    t0 = time.time()
    st, p = repair(n, seq, [(a, b), (N - 1 - L, N)], 97)
    print('int+tail L', L, a, st, len(p)-1 if p else '', round(time.time()-t0, 2), flush=True)
    a2 = random.randrange(b + 2, N - L) if b + 2 < N - L else None
    if a2 is None: continue
    t0 = time.time()
    st, p = repair(n, seq, [(a, b), (a2, a2 + L)], 97)
    print('int+int L', L, a, a2, st, len(p)-1 if p else '', round(time.time()-t0, 2), flush=True)
