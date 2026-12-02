"""Aggregate scan4 output: python3 -I summarize.py out_*.tsv  -> summary on stdout, fail list in fail_list.tsv"""
import sys, glob, collections
rows=[]
for f in sys.argv[1:]:
    for l in open(f):
        t=l.rstrip('\n').split('\t')
        if len(t)<10: continue
        n=int(t[0]); v2=int(t[1]); r256=int(t[4]); gmin=int(t[5]); kmin=int(t[6]); defl=t[7]
        capx,capt=t[8].split('@'); capx=int(capx); capt=int(capt); crude=int(t[9])
        bucket=t[10].strip() if len(t)>10 else None
        rows.append((n,v2,r256,gmin,kmin,defl,capx,capt,crude,bucket))
rows.sort()
def cls(r):
    v=r[1]; return "v2(n-4)=%d"%v if v<9 else "v2(n-4)>=9"
def parse_bucket(b):
    out=[]
    if b is None or b=='-': return out
    for tok in b.split():
        k,rest=tok.split(':'); E,rr=rest.split('@'); valid=not rr.endswith('?'); rr=rr.rstrip('?')
        out.append((int(k),int(E),int(rr),valid))
    return out
NB=max((r[0] for r in rows if r[9] is not None))
print("n range: 36 ..",rows[-1][0],"  (%d values);  exact buckets for n <= %d"%(len(rows),NB))
print()
print("== by v2(n-4)  (v = v2(m-1) = v2(n-4)-2): weight / cap / crude per-term route")
by=collections.defaultdict(list)
for r in rows: by[cls(r)].append(r)
print("class | count | weight ok | cap ok (t>=28) | crude Etot>=1 | gmin histogram")
for c in sorted(by):
    L=by[c]; w=sum(1 for r in L if r[5]=='-'); cp=sum(1 for r in L if r[6]<=0); cr=sum(1 for r in L if r[8]>=1)
    h=collections.Counter(r[3] for r in L)
    print("%s | %d | %d | %d | %d | %s"%(c,len(L),w,cp,cr,dict(sorted(h.items()))))
print()
print("== by n mod 256")
by2=collections.defaultdict(list)
for r in rows: by2[r[2]].append(r)
for k in sorted(by2):
    L=by2[k]; print("n%%256=%3d | %d | weight ok %d | cap ok %d | crude ok %d | v2(n-4)=%s"%(k,len(L),sum(1 for r in L if r[5]=='-'),sum(1 for r in L if r[6]<=0),sum(1 for r in L if r[8]>=1),sorted(set(r[1] for r in L))[:4]))
print()
print("== deficient label sets (label:deficit = 2-g(label)) : count by v2(n-4)")
ds=collections.defaultdict(collections.Counter)
for r in rows: ds[cls(r)][r[5].strip()]+=1
for c in sorted(ds): print(c, dict(ds[c].most_common(8)))
print()
print("== exact label-k^r buckets (n <= %d): min E over r<=40 per deficient label (E>=1 needed)"%NB)
stat=collections.defaultdict(lambda:[0,0,0])
fails=[]
for r in rows:
    if r[9] is None: continue
    bl=parse_bucket(r[9]); c=cls(r)
    if not bl: stat[c][0]+=1; continue
    ok=all(E>=1 for (k,E,rr,va) in bl)
    stat[c][1 if ok else 2]+=1
    if not ok: fails.append(r+(bl,))
print("class | no deficient label (weight ok) | all deficient-label buckets E>=1 | some bucket E<1")
for c in sorted(stat): print(c,stat[c])
worst=collections.defaultdict(lambda:(10**9,None))
for r in rows:
    if r[9] is None: continue
    for (k,E,rr,va) in parse_bucket(r[9]):
        key=(cls(r),k)
        if E<worst[key][0]: worst[key]=(E,(r[0],rr))
print("worst bucket per (class,label): E at (n,r):")
for key in sorted(worst): print(" ",key,worst[key])
# first failing r by class for label 4
fr=collections.defaultdict(collections.Counter)
for r in rows:
    for (k,E,rr,va) in parse_bucket(r[9]):
        if k==4 and E<1: fr[cls(r)][rr]+=1
print("label-4 failing r (argmin) histogram by class:",{c:dict(sorted(v.items())) for c,v in fr.items()})
# per-term quantity for bad n -> fail_list.tsv
with open('fail_list.tsv','w') as f:
    f.write("n\tv2(n-4)\tn%256\tdeficient(label:deficit)\tcap_excess@t\tcrude_Etot\texact_buckets(label:minE@r)\n")
    for r in rows:
        bad = r[5]!='-' or r[6]>0 or r[8]<1
        if r[0]<=131072 and bad:
            f.write("%d\t%d\t%d\t%s\t%d@%d\t%d\t%s\n"%(r[0],r[1],r[2],r[5].strip(),r[6],r[7],r[8],r[9] if r[9] else '-'))
print("fail_list.tsv written (n <= 131072, any of: weight fails / cap fails / crude route < 1)")
caps=[r for r in rows if r[6]>0]
print("cap failures (t>=28): %d, first: %s"%(len(caps),[(r[0],r[7],r[6]) for r in caps[:8]]))
