"""Exact arithmetic pilot of a two-range square-divisor sieve for v²+1."""
import argparse
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import re
import time


def small_square_roots(limit, cutoff, bad):
    prime = bytearray([1]) * (cutoff+1)
    prime[:2] = bytes(2)
    for q in range(2, isqrt(cutoff)+1):
        if prime[q]:
            prime[q*q::q] = bytes((cutoff-q*q)//q+1)
    root_count = hits = 0
    witnesses = []
    for p in range(5, cutoff+1, 4):
        if not prime[p]:
            continue
        g=2
        while pow(g,(p-1)//2,p)==1:
            g+=1
        r=pow(g,(p-1)//4,p)
        k=(-((r*r+1)//p)*pow(2*r,-1,p))%p
        modulus=p*p
        r+=p*k
        assert (r*r+1)%modulus==0
        r=min(r,modulus-r)
        witnesses.append([p,r])
        root_count+=1
        for start in (r,modulus-r):
            if start<=limit:
                times=(limit-start)//modulus+1
                hits+=times
                bad[start::modulus]=bytes([1])*times
    return root_count,hits,witnesses


def pell_square_roots(limit, cutoff, bad):
    max_n=limit**2+1
    max_k=max_n//((cutoff+1)**2)
    path_count=steps=hits=new=0
    witnesses=[]
    for k in range(1,max_k+1):
        if k%4 not in (1,2):
            continue
        a,b=isqrt(k),1
        if a*a==k:
            continue
        c,d=a+1,1
        max_den=isqrt(max_n//k)
        path_count+=1
        while b+d<=max_den:
            u,v=a+c,b+d
            delta=k*v*v-u*u
            steps+=1
            if delta==1 and v>cutoff and u<=limit:
                witnesses.append([k,u,v])
                hits+=1
                new+=not bad[u]
                bad[u]=1
            if delta>0:
                a,b=u,v
            else:
                c,d=u,v
    return max_k,path_count,steps,hits,new,witnesses


def h1_bad(v, primorial):
    n=v*v+1
    g=gcd(n,primorial)
    m=n//g
    if gcd(g,m)!=1:
        return True
    if m<855621001 or m%120%48>2:
        return False
    r=m//2 if m%2==0 else m
    return (r%7 in (1,2,4) and r%11 in (1,3,4,5,9)
            and r%13 in (1,3,4,9,10,12) and r%17 in (1,2,4,8,9,13,15,16)
            and isqrt(r)**2==r)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--limit",type=int,default=5000000)
    ap.add_argument("--cutoff",type=int,default=100000)
    ap.add_argument("--compare-h1",action="store_true")
    args=ap.parse_args()
    assert 1<=args.limit<=5000000 and args.cutoff>=2
    work=Path(__file__).resolve().parent
    bad=bytearray(args.limit+1)
    t=time.perf_counter()
    nroot,nhit,small_witnesses=small_square_roots(args.limit,args.cutoff,bad)
    k,paths,steps,hits,new,high_witnesses=pell_square_roots(args.limit,args.cutoff,bad)
    bound_bits=2*args.cutoff.bit_length()
    witness_bits=sum((lo.bit_length() for _,lo in small_witnesses))
    report=dict(limit=args.limit,cutoff=args.cutoff,small_primes=nroot,small_marks=nhit,
                max_k=k,farey_paths=paths,farey_steps=steps,large_hits=hits,
                new_from_large=new,bad=sum(bad),sieve_seconds=round(time.perf_counter()-t,4),
                max_root_bits=bound_bits,sum_root_bitlengths=witness_bits,
                byte_mask_sha256=hashlib.sha256(bad).hexdigest())
    if args.compare_h1:
        t=time.perf_counter()
        source=(work.parent/"alternatives/H1.lean").read_text(encoding="utf-8")
        p1=int(re.search(r"(?m)^def P1 : Nat := (0x[0-9a-f]+)$",source)[1],16)
        misses=surplus=0
        for v in range(1,args.limit+1):
            old=h1_bad(v,p1)
            misses+=old and not bad[v]
            surplus+=bad[v] and not old
        report.update(h1_bad_missing=misses,sieve_only=surplus,
                      compare_seconds=round(time.perf_counter()-t,3))
    stem=f"diagonal-{args.limit}-{args.cutoff}"
    (work/(stem+".json")).write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    (work/(stem+"-witnesses.json")).write_text(json.dumps(
        {"small_p_and_root":small_witnesses,"large_k_v_q":high_witnesses},
        separators=(",",":"))+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
