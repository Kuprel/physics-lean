# Continuing paths for Erdős 261

For \(w_j=j/2^j\), write \(x=\sum_{j\ge1}d_jw_j\) with each \(d_j\) zero or one. A representation in the infinite question is an infinite support, listed in increasing order. In particular a support containing all sufficiently large integers counts. A finite support does not count.

The recurrence below is the folded residual method in [Yi Yu, Theorem B and Corollary 1](https://zenodo.org/records/25107538/files/main.pdf). The numerical checks extend the ranges in that manuscript. No priority claim is intended.

## What an exact return certifies

After digit \(k\), set

\[
 R_k=2^k\left(x-\sum_{i=1}^k d_i w_i\right),\qquad
 s_k=2R_k-(k+2).
\]

Then \(R_{k+1}=2R_k-(k+1)d_{k+1}\). The total available tail in these units is \(k+2\), so \(0\le R_k\le k+2\) is necessary. It is also sufficient for a completion. The two digit choices cover that interval and the unscaled error tends to zero. The two endpoints give, respectively, all subsequent digits zero and all subsequent digits one. Every interior residual has an interior successor. In fact, choose one if \(2R_k>k+1\) and zero otherwise. The upper and lower strict inequalities persist.

For a dyadic target the residual is integral after its denominator has been cleared. For an interior integral state, \(u_k=|s_k|\) is at most \(k\) and has parity \(k\). Writing \(j=k+1\), we have

\[
 s_j=2s_k+j(1-2d_j),\qquad
 u_j=|2u_k-j|\quad\text{on every continuing path}.
\]

* At \(u_k>1\), exactly one digit is possible.
* At \(u_k=1\), exactly one digit stays interior. The other leads to an endpoint. It leads to the all-zero tail if \(s_k=-1\), and to the all-one tail if \(s_k=1\).
* At \(u_k=0\), both digits stay interior. They lead to opposite signed states, with the same absolute value. Both can continue indefinitely.

A path that stays in the interior forever has infinitely many ones and infinitely many zeros. Otherwise it would be at an endpoint just before its constant tail. Once a center has been encountered, the live paths descended from that center pair off by complementing all digits after the center. At any later visit to one, half of them can end in a finite representation and half in a cofinite representation, in addition to their interior continuations.

In particular, for \(x=1\), \(u_0=0\). Each visit to zero doubles the number of interior paths. Infinitely many zeros would give continuum many infinite representations, one for each binary choice sequence. If there are only finitely many zeros, finitely many interior paths remain, and all exits together give at most countably many additional representations. This is the precise unresolved step for the candidate \(x=1\). The original question also allows nondyadic rationals.

## A common center for many targets

Set \(N=1{,}000{,}000{,}000\). Every dyadic \(0<x<2\) with \(2^N x\) integral reaches an interior integral residual by taking an interior successor at every step up to \(N\). At that time, its continuing path belongs to the set of folded states

\[
 \{u\in\mathbb Z:0\le u\le N,\ u\equiv N\pmod2\}.
\]

The program `fold.cpp` advances this entire set, merging equal values. By time 3,056,135,784 there is just one value, 1,432,377,578. The program `checkfold.cpp` repeats the calculation using ordinary positive remainders and the strict digit comparison. It merges \(r\) and \(k+2-r\) by keeping the smaller, since they have identical folded futures. It obtains \(r=811{,}879{,}104\) at that same time, giving the same absolute value, and finds a common center at time **5,145,362,666**.

It follows that every target in this range has continuum many infinite expansions if and only if 1 does. For the reverse direction, if the future of the common state has only finitely many zeros, then any of the finitely many prefixes up to \(N\) has either reached an endpoint or has at most countably many continuations. This equivalence makes no claim about dyadic targets of larger reduced denominator.

## Integer calculations

In this directory, build and run the following. The absolute-value and positive-remainder implementations independently compute the complete return list through 250 billion. The two final programs start at that checkpoint and track a signed and an absolute-value state. At the checkpoint either sign gives the same folded future.

```sh
for f in returns mirror fold checkfold extend signs
do
  c++ -std=c++17 -O3 -Wall -Wextra -pedantic "$f.cpp" -o "$f"
done
./returns 250000000000 > returns.log
./mirror 250000000000 > mirror.log
./fold 1000000000 15000000000 > fold.log
./checkfold 1000000000 3056135784 5145362666 > checkfold.log
./extend 250000000000 240349432258 1500000000000 > extend.log
./signs 250000000000 240349432258 1500000000000 > beyond.log
python3 count.py
```

Each recurrence uses 64-bit integers with all intermediate states well inside the range. These are external numerical checks. The Lean files in the parent directory cover different parts of the argument.

Through time 1,500,000,000,000 there are 17 visits to zero including time zero, and 32 visits to one for the trajectory starting at zero. The last two visits to zero are 129,465,909,326 and 212,089,391,806. With \(z(k)\) the number of earlier zero times, each visit to one at time \(k\) contributes \(2^{z(k)-1}\) finite exits and the same number of cofinite exits. Every live prefix at the final checkpoint has an infinite interior extension.

| Family | Interior prefixes | Finite exits | Cofinite exits | Certified infinite representations |
|---|---:|---:|---:|---:|
| All paths for \(x=1\) | 131,072 | 332,051 | 332,051 | at least 463,123 |
| Descendants of one prefix at the common center | 8 | 18 | 18 | at least 26 |

For \(x=w_n\) with \(2\le n\le 10^9\), take the all-zero prefix through \(n\), which has interior residual \(n\). Continue to the common center. All 18 later finite exits use only indices larger than \(n\). They are distinct from the earlier greedy solution established in the [finite check](../README.md), whose last term is before the common center. This yields **at least 19 distinct finite decompositions for every starting value in that range**. For \(n=1\) use the same solutions as for \(n=2\).

These counts use disjoint classes of prefixes. They do not assume that the return process keeps recurring past the checkpoint.
