import sys, itertools
exec(open('m_even.py').read().split('if __name__')[0])
from collections import defaultdict
M=int(sys.argv[1]); R=int(sys.argv[2]); L=int(sys.argv[3])
byA=defaultdict(lambda: (10**9,None)); lowm=[]
for m in range(6, M+1, 2):
    if m & (m-1) == 0: continue
    nf, nb, w, ex = term_scan(m, R, L, maxfail=100000)
    a=v2(m)
    if w is not None and w[0] < byA[a][0]: byA[a]=(w[0], (m, w))
    if nb: lowm.append((m, nb, w))
print("M<=%d rows<=%d labels<=%d" % (M,R,L))
for a in sorted(byA): print("  a=%d: min exact bucket margin %s" % (a, byA[a]))
print("  m with a bucket margin < 1:", lowm[:10])
