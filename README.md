# Two infinite obstructions to Chung’s central binomial gcd formula

Let **P** be the largest prime power at most **n**, let **p** be its prime base,
and put **b = n − P**. The quantity in question is

```
G(n) = gcd { choose(n,k) : b < k < n−b, gcd(n,k) = 1 }.
```

Chung’s Conjecture 5.2 predicts **G(n) = np** for odd n > 2 that are not prime
powers. There are infinitely many counterexamples and infinitely many equality
cases. **No fixed real multiple of np works beyond any threshold.** There are
also infinitely many even counterexamples outside the class 2^r + 2.

## Results

[Challenge.lean](Challenge.lean) gives the four definitions and all 15 statements.
[Solution.lean](Solution.lean) proves the same statements independently. All the
names below have namespace `Chung` and are listed in [comparator.json](comparator.json).

| Targets | What is certified |
| --- | --- |
| `gcdCoprimeBand_odd_family`, `gcdCoprimeBand_odd_infinite`, `not_gcdCoprimeBand_odd` | Three free ternary positions, infinitude of distinct exceptions, and the negated universal assertion. |
| `cubic_logarithmic_count` | At least choose(B+3,3) distinct exceptions below 3^(212428 + 5887440 B) for every natural B. |
| `sharp_bounded_gaps`, `logarithmic_count` | In each block of 3,613,802 consecutive positive j there is a row 177148·3^(34+36j)+3 with 3n dividing G(n) but 27 not dividing it. Also an explicit count below an exponential cutoff. |
| `every_cadence` | For each q > 0 and L, a stride d > 0 and wait bound C work for every B. All indices j = B+q(k+id), 0 ≤ i ≤ L, for some k ≤ C, yield exceptions with a dyadic witness in (3^(21+84j), n), n = 3^(21+84j)+3^(6+84j)+3. |
| `gcdCoprimeBand_five_infinite`, `five_seed` | Infinitely many rows (5^30+1)·5^(49+1386j)+5, including j = 0, with 5n dividing G(n) but 125 not dividing it. They defeat both np and 3np. |
| `gcdCoprimeBand_exact` | A single exact evaluation, including P, p and b (below). |
| `gcdCoprimeBand_even_infinite` | The infinitude part of the even question on p. 11, with admissible index n/2−1 and n ≠ 2^r+2 for every r. |
| `binary_equality`, `gcdCoprimeBand_equality_infinite` | Equality on non-prime-powers 2^(a+1)+1 with a > 0, including all 2^(10m+5)+1. |
| `no_eventual_multiplier`, `no_real_multiplier` | Failure above every threshold, for each natural or real multiplier respectively. |

The waiting bounds concern **exponent indices**, not consecutive integers n.
The counts are lower bounds, not positive natural or logarithmic density.
No classification of all even rows or resolution of Conjectures 5.1 and 5.3 is claimed.

## Proof guide

* In [Family](Chung/Family.lean) take n = 2·3^e + 3^s + 3^t + 3 with
  (e,s,t) = (212427,66,42) + 5887440·(a+b+c,a+b,a). Bertrand’s postulate
  places P above 3^e. Residues exclude both neighbors that could obstruct
  the strict band, which contains the coprime index ⌊n/2⌋. Lucas reduces the
  coefficients of row n−1 to 36 masks. After the multiples of three and
  the edge pairs, [six divisors](Chung/Cover.lean) block all 20 interior
  choices of k. The identity k·choose(n,k) = n·choose(n−1,k−1) forces 3n
  into G(n), whereas 9 does not divide np. [Count](Chung/Count.lean)
  recovers the three exponents from n and counts the entire simplex a+b+c ≤ B.
* [SharpThree](Chung/SharpThree.lean) and [Five](Chung/Five.lean) use two
  clusters instead. Kummer witnesses cap the forced valuations. In
  [Gaps](Chung/Gaps.lean), normalize 177147x by a power of u = 387421549,
  then cross with R = u²/3^36. The inequalities 1 < R ≤ 177148/177147
  and R^3613802 > u suffice. [Packets](Chung/Packets.lean) instead uses a
  small one-sided return of an irrational rotation.
* [Exact](Chung/Exact.lean) proves

  ```
  n = 3^45 + 3^34 + 3 = 2954329383732533365215
  P = p = 2954329383732533365103, b = 112
  G(n) = 3np = 26184186322756351136912428394595506505276435.
  ```

  Prime certificates and integer-root brackets close the gap above P.
  For primes dividing n or equal to P, a few indices suffice to bound
  valuations. For every other prime q ≤ n its own top power is an
  admissible no-carry index. There is no expansion of the binomial row.
* [Even](Chung/Even.lean) takes n = 2·3^(67+420j)+3^25+3. The obstruction
  uses 330 and n is divisible by four. [Ordinary](Chung/Ordinary.lean)
  uses the indices 2 and 2^a to force the opposite conclusion in the
  binary family. The equality rows force any eventual multiplier to be
  one; unbounded exceptions exclude that value.

## Checking

Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
With dependencies available, run:

```sh
lake --wfail build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env leanchecker Solution
python3 scripts/check_cover.py
python3 scripts/check_rows.py
scripts/verify-comparator.sh
```

The helper adds the toolchain’s con-ron and Nanoda executables to a temporary
configuration, so that Lean, con-ron in verified mode and Nanoda check the same export.
Only the isolated challenge contains statement placeholders. The proof library
and solution import no such placeholders; the audit checks private declarations too.

## Sources and scope

* Chan-Liang Chung, [arXiv:2612.11603v1](https://arxiv.org/abs/2612.11603v1), §5.
* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean): definitions and documentation under Apache-2.0.
* [Earlier single counterexample](https://github.com/the-omega-institute/trureturing/issues/41757), n = 10460353935; infinitude question #302902 (linked in [the metadata](formalization.yaml)), with an example at 4782975. These results concern families, not priority for a single refutation.
