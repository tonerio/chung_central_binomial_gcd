"""Auxiliary exact checks on the arithmetic certificates. Python 3.9+, no packages."""
from math import comb, gcd, isqrt, prod
from fractions import Fraction
from itertools import combinations
import json


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def isprime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def carries(n, k, q):
    positions = []
    i, d = 1, q
    while d <= n:
        if k % d + (n-k) % d >= d:
            positions.append(i)
        i, d = i+1, d*q
    return positions


def direct_band(n):
    top = max(p**j for p in range(2, n+1) if isprime(p)
              for j in range(1, n.bit_length()) if p**j <= n)
    b = n-top
    return {'b': b, 'actual': gcd(*(comb(n,k) for k in range(b+1,top) if gcd(n,k)==1))}


A = 3**11
STEP = 3**36
V = 387421549
U = V**2
X = 3**34
N = (A+1)*X+3
P = N-112
L = N//285
CUBE = 14348909**3
V5 = 5**42+3666
SQ5 = 4067383956680332078411439983
# For each p: (a generator candidate, complete prime list of p-1 with multiplicity).
CERTS = {
    P: (5, [2,1477164691866266682551]),
    1477164691866266682551: (41, [2,5,5,281,2287,45971262352933]),
    45971262352933: (2, [2,2,3,7,23,47,293,1727881]),
    L: (2, [2,23,1487,4643,32639730943]),
    32639730943: (5, [2,3,7,7,13,8539961]),
    V5: (2, [2,3,5,41,3221,19699,26641,109357769372557]),
    109357769372557: (2, [2,2,3,5903,34421,44851]),
    SQ5: (5, [2,3,337,3581,5281,10477,93563,108510671]),
}


def certify(p):
    if p not in CERTS:
        check(p<400000000 and isprime(p), ('trial prime',p))
        return
    g, fs = CERTS[p]
    check(prod(fs)==p-1 and 1<g<p and pow(g,p-1,p)==1, ('Lucas test',p))
    for q in set(fs):
        certify(q)
        check(pow(g,(p-1)//q,p)!=1, ('non-generator',p,q))


def floor_root(m, e):
    a,b = 1,1 << ((m.bit_length()+e-1)//e)
    while b-a>1:
        x = (a+b)//2
        if x**e<=m:
            a=x
        else:
            b=x
    check(a**e<=m<(a+1)**e, ('integer root',m,e))
    return a


def max_prime_power(n,p):
    certify(p)
    for m in range(p+1,n+1):
        # The Fermat violation rules out a prime. The second test rules out
        # every power of exponent >= 2, including powers of a composite base.
        check(pow(2,m-1,m)!=1, ('not a Fermat witness',m))
        for e in range(2,m.bit_length()):
            check(floor_root(m,e)**e!=m, ('proper power',m,e))
    return n-p


def lucas_support(m,p):
    # Generate digitwise subindices from the row itself, not the predicted sparse pattern.
    power,J=1,[0]
    while m:
        m,r=divmod(m,p)
        J=[j+a*power for a in range(r+1) for j in J]
        power*=p
    return sorted(J)


def legendre(n,k,q):
    a,b,c=n,k,n-k
    v=0
    while a:
        a//=q
        b//=q
        c//=q
        v+=a-b-c
    return v


def precise_row():
    certify(14348909)
    check(N==2954329383732533365215 and A*X<CUBE<N, 'cube')
    check(N%8==7 and N%9==3 and N==3*5*19*L and 19<L<P<=N, 'N')
    certify(L)
    b=max_prime_power(N,P)
    check(b==112 and b<isqrt(N) and N<2*P and N%P, 'threshold')
    ks=[j+1 for j in lucas_support(N-1,3)]
    check(len(ks)==12, 'support')
    details=[]
    for k in ks:
        check(legendre(N-1,k-1,3)==0,'Lucas vs Legendre')
        check(not (b<k<P and gcd(N,k)==1),k)
        details.append([k,gcd(N,k),b<k<P])
    # Upper witnesses for all primes in the forced divisor 3*N*P.
    witnesses={3:3**44+1,5:127,19:127,L:127,P:127}
    valuations={}
    for q,k in witnesses.items():
        check(b<k<P and gcd(N,k)==1,'bad k')
        pos=carries(N,k,q)
        check(len(pos)==legendre(N,k,q)==(2 if q==3 else 1), ('valuation',q))
        valuations[str(q)]={'k':k,'carries':pos}
    # Every other prime q <= N is eliminated simultaneously by the digit
    # test at its own largest power <= N (strictly between b and P).
    # This uses the general argument in the report, NOT a loop over 10^21 primes.
    G=3*N*P
    check(prod(q**len(valuations[str(q)]['carries']) for q in witnesses)==G,'factorization')
    check(G%27!=0 and G%9==0 and (N*P)%9, 'sharp')
    # Negative controls inside the same row. k=1 is lost only by the band test;
    # x+1 lies in the band and is blocked only by coprimality.
    check(legendre(N,1,3)==1 and gcd(1,N)==1,'broadened lower endpoint')
    check(b<X+1<P and gcd(N,X+1)==5 and legendre(N,X+1,3)==1,'drop coprimality')
    check(b<X+2<P and gcd(N,X+2)==19 and legendre(N,X+2,3)==1,'drop second blocker')
    # Formula sometimes holds; negating pointwise instead of universally is wrong.
    check(direct_band(15)['actual']==195,'ordinary control')
    return dict(N=N,lower_prime_power=CUBE,P=P,b=b,prediction=N*P,exact_gcd=G,
                lucas_k_gcd_inband=details,upper_witnesses=valuations,
                upper_coverage='all other primes by largest-power lemma in Chung/Exact.lean')


def five_and_ordinary():
    certify(V5)
    certify(SQ5)
    a,x,d,u=5**30,5**49,5**1386,V5**33
    n=(a+1)*x+5
    check(d<u and a*u<(a+1)*d,'5-adic crossing ratio')
    check(a*x<SQ5**2<n and len(str(n))==56,'5-adic square witness')
    check(x%11274600==5702525 and (x*d-x)%11274600==0 and n%11274600==3546255,'5-adic period')
    check(n%25==5 and n%8==7 and n%43==2 and n%3==0,'5-adic gap conditions')
    check({pow(43,i,8) for i in range(1,9)}=={1,3},'43 control')
    ks=[j+1 for j in lucas_support(n-1,5)]
    check(len(ks)==20 and all(k<=4 or k>=n-4 or gcd(n,k)>1 for k in ks),'5-adic blockers')
    k=5**78+1
    check(gcd(n,k)==1 and x+4<k<a*x and carries(n,k,5)==[1,79] and legendre(n,k,5)==2,'5-adic sharp')
    good=direct_band(33)
    check(good['actual']==66 and good['b']==1,'ordinary base case')
    for m in range(40):
        r=10*m+5
        v=2**r+1
        check(v%33==0 and gcd(v,2)==1 and carries(v,2**(r-1),2)==[r],'ordinary controls')
    return {'five_seed':n,'five_square':SQ5**2,'five_lucas_gcd':[gcd(n,k) for k in ks],
            'five_k':k,'five_v':V5, 'ordinary_33':good, 'ordinary_exponents_checked':40}


def fast_crossing():
    certify(V)
    R = Fraction(U, STEP)
    check(1 < R < Fraction(A+1,A), 'fast overshoot')
    # Outward rounding on a decimal exponent ladder. Both sides of the threshold.
    def bounds(k):
        d = 10**18
        lo = hi = Fraction(1)
        for digit in str(k):
            lo = Fraction(int(lo**10 * R**int(digit)*d), d)
            hi = Fraction(int(hi**10 * R**int(digit)*d)+1, d)
        return lo, hi
    check(bounds(3613801)[1] < V < bounds(3613802)[0], 'crossing budget')
    check(STEP%5 == STEP%19 == 1 and (X%5,X%19) == (4,17), 'period')
    return {'normalizer': V, 'first_power_over_normalizer': 3613802}


def additional_masks():
    even = []
    for j in range(4):
        e = 67+420*j
        n = 2*3**e + 3**25 + 3
        check(n%330 == n%4 == 0 and gcd(n,n//2-1)==1, 'even row')
        check(pow(3,e,1968120)==1110987, 'even period')
        keep = [k+1 for k in lucas_support(n-1,3) if gcd(k+1,n)==1]
        check(keep == [1,n-1], 'even masks')
        even.append(e)
    for B in range(31):
        rows = {(212427+5887440*(k-2),66+5887440*(j-1),42+5887440*i)
                for i,j,k in combinations(range(B+3),3)}
        check(len(rows)==comb(B+3,3), 'simplex cardinality')
        check(all(2<=t<s<e<=212427+5887440*B for e,s,t in rows), 'digit separation')
    return {'even_exponents': even, 'simplex_checked_through': B}


if __name__ == '__main__':
    print(json.dumps(dict(precise=precise_row(), extensions=five_and_ordinary(),
                          crossing=fast_crossing(), masks=additional_masks()), indent=2))
