"""First r with E(r) < 1 for label-4^r buckets, representative m per v = v2(m-1)=v2(n-4)-2 (uses bucket_r40.run)."""
import sys

exec(open('bucket_r40.py').read().split('if __name__')[0])
R=int(sys.argv[1]) if len(sys.argv)>1 else 48
print("m  n  v2(n-4)  first r with E<1 (label 4)   min E (r)   E(1..12)")
for v in range(3,10):
    for mult in (1,3):
        m=1+(2**v)*mult
        wk,vp,out=run(m,4,R)
        first=next((r for (r,E,_,_) in out if E<1),None)
        mn=min((E,r) for (r,E,_,_) in out)
        print(m,4*m,v+2,first,mn,[E for (r,E,_,_) in out[:12]])
