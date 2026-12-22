"""Check the residue period, the 36 Lucas masks and the six-prime cover.
Requires only Python 3.9+. This is an aid to reading the Lean proof.
"""
from itertools import product
from math import gcd, isqrt, prod

PRIMES = (5, 11, 17, 19, 53, 1259)
L = 5887440
D = prod(PRIMES)
M = 8 * D


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert all(all(p % d for d in range(2, isqrt(p) + 1)) for p in PRIMES)
    assert pow(3, L, M) == 1
    a, b, c = [pow(3, d, M) for d in (212427, 66, 42)]
    assert (a, b, c) == (2108293427, 5333084969, 1118974569)
    total = 2*a + b + c + 3
    assert total % M == D and D % 8 == 3
    counts = dict(multiple_of_three=0, edge=0, covered=0)
    for i, j, h, ell in product(range(3), range(2), range(2), (1, 2, 3)):
        k = i*a + j*b + h*c + ell
        # Only use the residue k for primes in D, never for the mod-3 test.
        if ell == 3:
            counts["multiple_of_three"] += 1
        elif (i, j, h) in ((0, 0, 0), (2, 1, 1)):
            assert gcd(k, D) == 1
            counts["edge"] += 1
        else:
            witness = next(p for p in PRIMES if k % p == 0)
            assert total % witness == 0
            counts["covered"] += 1
            print((i, j, h, ell), witness)
    assert list(counts.values()) == [12, 4, 20]
    print("period", L, "modulus", M, counts)


if __name__ == "__main__":
    check()
