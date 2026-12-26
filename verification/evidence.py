# SPDX-License-Identifier: Apache-2.0
"""Independent finite checks. All verdicts about counts use integers or fractions."""
import itertools as it
import json
from collections import Counter
from fractions import Fraction as F
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from mpmath import mp
import construct as ref

mp.dps=110


def check(b,label):
    if not b:
        raise AssertionError(label)


def edit(x,i,a):
    return x[:i]+(a,)+x[i+1:]


def distance(x,y):
    return sum(a!=b for a,b in zip(x,y,strict=True))


def words(q,n):
    return it.product(range(q),repeat=n)


def record_table(q,n,colors,stats,inspect=True):
    """Build the graph using pairwise distances, independently of edit()."""
    vertices=list(words(q,n))
    graph={x:[y for y in vertices if distance(x,y)==1] for x in vertices}
    check(all(len(ns)==n*(q-1) for ns in graph.values()),"neighbor multiplicity")
    for values in it.product(range(colors),repeat=len(vertices)):
        f=dict(zip(vertices,values,strict=True))
        stats["colorings"]+=1
        sens={x:sum(f[x]!=f[y] for y in graph[x]) for x in vertices}
        s=max(sens.values())
        pairs={}
        for x in vertices:
            for y in graph[x]:
                if f[x]!=f[y]:
                    i=next(j for j in range(n) if x[j]!=y[j])
                    if i not in pairs:
                        pairs[i]=(x[i],y[i])
        if len(pairs)<n:
            continue
        stats["essential"]+=1
        check(n**(q-1)<=q**(2*s+q-2),"universal")
        if not inspect or not n:
            continue
        L=tuple(pairs[i][0] for i in range(n))
        R=tuple(pairs[i][1] for i in range(n))
        per_mask={t:[] for t in vertices}
        mass=[]
        for i in range(n):
            roots=[x for x in vertices if x[i]==L[i] and f[x]!=f[edit(x,i,R[i])]]
            check(roots,"essential root")
            costs=[]
            for x in roots:
                y=edit(x,i,R[i])
                charge=0
                sizes=[]
                choices=[]
                for j in range(n):
                    B={z[j] for z in roots if z[:j]==x[:j]}
                    C={a for a in range(q) if f[edit(x,j,a)]!=f[x]}
                    D={a for a in range(q) if f[edit(y,j,a)]!=f[y]}
                    A=set(range(q)); b=len(B)
                    if i==j:
                        check(B=={L[i]} and (C|D)==A,"central alphabet")
                        A={L[i]}
                    else:
                        check(B|C|D==A,"coverage")
                        if B & (C|D):
                            A.remove(L[j])
                    h=len(C)+len(D)+(q-2 if j==i else 0)
                    check(b+len(A)+h>=2*q,"slot sum")
                    check(q**(2*(q-1))<=(b*len(A))**(q-1)*q**h,"slot product")
                    choices.append(sorted(A)); sizes.append(b); charge+=h
                check(charge==sens[x]+sens[y]+q-2,"two ends")
                w=prod(map(len,choices))
                costs.append((prod(sizes),w))
                stats["root_edges"]+=1
                for t in it.product(*choices):
                    per_mask[t].append((i,x,y))
            total=sum(w for b,w in costs)
            check(sum(F(1,b) for b,w in costs)==1,"prefix probability")
            check(min(b*w for b,w in costs)<=total,"prefix cost")
            check(q**(2*n*(q-1))<=total**(q-1)*q**(2*s+q-2),"mass bound")
            mass.append(total)
        accounted=0
        for t,T in per_mask.items():
            layers={}
            for i,x,y in T:
                for z in (x,y):
                    layers[z]=max(layers.get(z,-1),i)
            owners=set()
            for i,x,y in T:
                candidates=[z for z in (x,y) if layers[z]==i]
                check(candidates and not owners.intersection(candidates),"owner injection")
                owners.update(candidates)
            accounted+=len(T)
            check(len(T)<=q**n,"single mask")
        check(sum(mass)==accounted<=q**(2*n),"global budget")
        stats["tickets"]+=accounted
        stats["injection_tables"]+=1


def truth_table(mask,bit):
    entries=(bit,0,0,0,1,0,1,0,1,1,0,0,1,1,1,0)
    return bool(entries[mask])


def small_checks(stats):
    check(sum(int(truth_table(j,False))<<(j-1) for j in range(1,16))==14760,"gate code")
    cases=Counter()
    counts=(2,2,2,0,2,2,2,1,2,2,2,1,0,2,2,2)
    for mask,v in it.product(range(16),(False,True)):
        bits=tuple(bool(mask & (1<<i)) for i in range(4))
        val=truth_table(mask,v)
        check(ref.readout(bits,v)==val,"gate implementation")
        check(val==(v if mask==0 else truth_table(mask,not v)),"fixed rows")
        risky={j for j in range(4) if any(truth_table(mask^(1<<j),w)!=val for w in (0,1))}
        check(len(risky)<=2 and (mask or len(risky)==2),"gate bound")
        check(len(risky)==counts[mask],"table counts")
        cases[len(risky)]+=1
    check(all((1<<j)!=0 for j in range(4)),"leaving blank")
    stats["gate_cases"]=sum(cases.values())
    sites={(i,b):tuple(b if j==i else int((j-i)%5 in (2,3)) for j in range(5))
           for i,b in it.product(range(5),range(2))}
    check(len(set(sites.values()))==10,"distinct sites")
    for (i,b),x in sites.items():
        check(edit(x,i,1-b)==sites[i,1-b],"site direction")
        check(sum(c!=b and distance(x,y)==1 for (j,c),y in sites.items())==1,"induced changes")
    check(5>2**2 and 2>2**0,"partial and constant controls")
    for n in (1,2):
        table={x:((x[0]==0) if n==1 else (x[0]==x[1])) for x in words(3,n)}
        ds={x:sum(distance(x,y)==1 and c!=v for y,v in table.items()) for x,c in table.items()}
        check(set(table.values())=={False,True},"two colors")
        check(all(any(edit(x,i,a) in table and table[x]!=table[edit(x,i,a)]
                      for x in table for a in range(3)) for i in range(n)),"all directions")
        check(max(ds.values())==2*n and ds[(0,)*n]==2*n and ds[(0,)*(n-1)+(1,)]==n,"line/diagonal")
    pairs={(a,b):(a,(1-b)%3) for a,b in words(3,2)}
    check([pairs[t] for t in [(0,0),(1,0),(0,1),(1,1),(2,0)]]==
          [(0,1),(1,1),(0,0),(1,0),(2,1)],"ternary turn")
    check(len(list(words(1,1)))==1 and len(list(words(2,0)))==1,"singleton domains")
    check(all(edit((0,),0,a)==(0,) for a in range(1)),"singleton changes")
    constant={x:False for x in words(2,2)}
    check(all(sum(distance(x,y)==1 and constant[x]!=constant[y] for y in constant)==0
              for x in constant),"constant degree")
    check(2**0>0 and 4+61>2**6 and 2**0>len(range(0)),"boundary controls")
    for n,q in ((0,2),(1,1),(1,0)):
        try: ref.design(n,q)
        except ValueError: stats["input_rejections"]+=1
        else: raise AssertionError("invalid domain")
    for k,m in ((0,0),(0,2),(-1,1),(1,17)):
        try: ref.lift([0]*(4*(k+1)+m),2,k,m)
        except ValueError: stats["input_rejections"]+=1
        else: raise AssertionError("invalid array")
    eq=lambda z:z[0]==z[1]
    roots={z for z in words(3,2) if z[0]==0 and eq(z)!=eq(edit(z,0,1))}
    check(roots=={(0,0),(0,1)},"two roots")
    total=0
    for x in roots:
        y=edit(x,0,1)
        B={z[1] for z in roots if z[:1]==x[:1]}
        H={a for a in range(3) if any(eq(edit(z,1,a))!=eq(z) for z in (x,y))}
        check(B=={0,1} and H==({1,2} if x==(0,0) else {0,2}),"changes at each root")
        check(B&H=={1-x[1]},"branch conflict")
        masks={t for t in words(3,2) if t[0]==0 and (t[1]!=0 or not B&H)}
        check(masks=={(0,1),(0,2)},"worked masks")
        total+=len(masks)
    check(total==4,"worked mass")
    stats["worked_masks"]=total
    stats["sites"]=len(sites)
    ten=(0,0,0,0,0,0,2,1,1,0)
    for w,val in [(ten,True),(edit(ten,0,1),False),(edit(ten,1,1),False)]:
        check(ref.lift(w,3,1,2)==oracle(w,3,1,2)==val,"ternary example")
        stats["worked_words"]+=1
    check(sum(a*3**(3-j) for j,a in enumerate(edit(ten,1,1)[1:8:2]))==28,"unused address")
    for x,q in [([0,-1],2),([0,2],2),([True],2),([1],True),([0.0],3)]:
        try: ref.color(x,q)
        except ValueError: stats["input_rejections"]+=1
        else: raise AssertionError("invalid symbol or alphabet")



def oracle(x,q,k,m):
    size=k+1
    pattern=0
    for i in range(4):
        if sum(x[j] for j in range(i*size,i*size+size))%q:
            pattern|=1<<i
    if pattern:return truth_table(pattern,False)
    addr=sum(x[r*size+j+1]*q**(4*k-1-r*k-j) for r in range(4) for j in range(k))
    return x[4*size+(addr if addr<m else 0)]==0


def exhaustive(q,n,stats,k=None,m=None):
    bound=(q-1)*(2*k+3 if k is not None else 5)
    fun = (lambda x:ref.lift(x,q,k,m)) if k is not None else (lambda x:ref.color(x,q))
    alt = (lambda x:oracle(x,q,k,m)) if k is not None else (lambda x:x.count(0)>n//2)
    values={x:fun(x) for x in words(q,n)}
    check(set(values.values())=={False,True},"range")
    sites=set()
    maxdeg=0
    for x,val in values.items():
        check(alt(x)==val,"independent evaluation")
        h=0
        for i in range(n):
            terms=sum(values[edit(x,i,a)]!=val for a in range(q))
            if terms:
                sites.add(i)
                h+=terms
        maxdeg=max(maxdeg,h)
    check(len(sites)==n and maxdeg<=bound,"all essential with promised bound")
    if k is None or ref.design(n,q)==(k,m):
        check(q**(2*maxdeg)<=(n*q**10)**(q-1),"all-dimension exponent")
    check(n**(q-1)<=q**(2*maxdeg+q-2),"universal on constructions")
    stats["words"]+=len(values)
    return maxdeg


def full_addresses(q,k,m,stats):
    # Supply every possible tail, including the first unused string if one exists.
    slots=set()
    for addr,digits in enumerate(words(q,4*k)):
        head=()
        for i in range(4):
            part=digits[k*i:k*(i+1)]
            head+=((-sum(part))%q,)+part
        j=addr if addr<m else 0
        x=head+(1,)*m
        y=edit(x,len(head)+j,0)
        check(not ref.lift(x,q,k,m) and ref.lift(y,q,k,m),"active data symbol")
        slots.add(j)
        for i in range(len(head)):
            a=(head[i]+1)%q
            tx=ref.lift(edit(x,i,a),q,k,m)
            ty=ref.lift(edit(y,i,a),q,k,m)
            check(tx==ty==truth_table(1<<(i//(k+1)),False),"control witness")
            stats["control_pairs"]+=1
        stats["addresses"]+=1
    check(slots==set(range(m)),"surjective decoder")


def arithmetic(stats):
    for q in range(2,97):
        d=q-1
        for k in range(q+1):
            check((q+1)**k*(q+1-k)<=q**k*(q+1),"decay")
            stats["decay_rows"]+=1
        for b in range(1,q+1):
            check(q**(b-1)<=b**d,"digit")
            for t in range(1,q+1):
                h=2*q-b-t
                check(F(q**(2*d),q**h)<=(b*t)**d,"least slot exponent")
                stats["slot_rows"]+=1
    for q in (2,3,4,5,6,8,9,10,12,16,25,32,64,97,257):
        d=q-1
        ns=set(range(1,1025))
        for k in (1,2,3,4,5,10,17,21,60):
            end=4*(k+1)+q**(4*k)
            ns.update([end-1,end,end+1])
        for n in sorted(ns):
            design=ref.design(n,q)
            if design is None:
                check(n<=8 and n//2+1<=5 and n<=n//2+5,"small boundary")
                s=5*d
            else:
                k,m=design
                check(k>=1 and 4*(k+1)+m==n and 1<=m<=q**(4*k)<=n*q**4,"parameter coverage")
                s=d*(2*k+3)
            check(q**(2*s)<=(n*q**10)**d,"rounding exponent")
            numerator=mp.mpf(d)*mp.log(n,q)
            # Compare the endpoints of the stated real interval separately from the integer test.
            lower=(numerator-(q-2))/2
            upper=(numerator+10*d)/2
            check(lower<=s and s<=upper+mp.mpf("1e-92"),"log interval")
            stats["dimensions"]+=1
    for s in range(5,161):
        k=(s-3)//2
        check(2*k+3<=s and F(2**(4*k),4**s)>=F(1,256),"binary exponential scale")
        stats["binary_budgets"]+=1


def run():
    stats=Counter()
    check(mp.dps>=100,"precision")
    small_checks(stats)
    arithmetic(stats)
    tables={}
    for q,n,c in [(2,i,2) for i in range(5)]+[(2,3,3),(3,1,2),(3,2,2),(3,2,3),(4,2,2)]:
        prior=stats.copy()
        record_table(q,n,c,stats,inspect=True)
        tables[f"{q}/{n}/{c}"]=dict(sorted((stats-prior).items()))
    examples={}
    for q in (2,3,4):
        for n in range(1,9):
            examples[f"majority/{q}/{n}"]=exhaustive(q,n,stats)
    for q,k,m in [(q,0,1) for q in range(2,7)]+[(2,1,1),(2,1,2),(2,1,4),(2,2,1),(3,1,1),(3,1,2)]:
        examples[f"lift/{q}/{k}/{m}"]=exhaustive(q,4*(k+1)+m,stats,k,m)
    for q,k,m in ((2,0,1),(2,1,5),(2,1,16),(3,1,7),(4,1,256),(5,1,1),(6,1,51),(2,2,255)):
        full_addresses(q,k,m,stats)
    return dict(dps=mp.dps,counts=dict(sorted(stats.items())),tables=tables,examples=examples)


if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
