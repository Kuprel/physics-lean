# Erdős problem 261 — finite bound and Lean reductions

## Result and scope

For every integer \(1\le n\le 1{,}000{,}000{,}000\), the number \(n/2^n\)
is a finite sum of at least two distinct terms \(j/2^j\) with \(n<j\le 4{,}558{,}298{,}126\).
This is a computer-assisted finite result. Two C++ programs check the numerical premise
using integer arithmetic. Lean proves the general implication from this premise to
the representation property. The billion-case computation is outside Lean.

The unbounded assertion is [part (ii)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/261.lean).
Part (iii) asks about a rational with continuum many infinite representations.
Neither follows from a finite computation.

## The test

Write \(w(j)=j/2^j\). At index \(n\ge 2\) start with \(r_n=n\).
For \(j>n\) take the next term if \(2r_{j-1}\ge j\). If \(d_j\) is the indicator of taking it, then

\[
r_j=2r_{j-1}-jd_j=(2r_{j-1})\bmod j
   =2^j\left(w(n)-\sum_{n<i\le j}d_iw(i)\right).
\]

Indeed \(0\le r_{j-1}\le j-1\) by induction, so one subtraction suffices.
Zero is absorbing and certifies exact equality. Every selected weight is strictly smaller
than \(w(n)\), hence at least two terms were used. For \(n=1\) use the solution for
\(n=2\) since \(w(1)=w(2)\). For example \(w(2)=w(3)+w(4)+w(6)\).

At a common cutoff \(N=10^9\), each of these trajectories has a state in
\(\{0,\ldots,N\}\). Two equal states at the same time have identical futures.
It suffices to advance the set of all these states, periodically dropping zero
and merging duplicates. This proves a stronger finite property for every integer
residual at the cutoff, even those not reached from a smaller starting value.

* `verify.cpp` advances every positive state from 1 to \(N\) for 256 steps and
  then merges duplicates. All subsequent rounds apply the same update.
  At index 3,056,860,605 only state 1,383,875,184 remained.
* `signed.cpp` starts at \(K=N+20\). It first finds a superset of possible
  residues modulo \(2^{20}\) by starting with 0 modulo 1 and, at step \(a=1,\ldots,20\),
  allowing both \(2r\) and \(2r-(N+a)\) modulo \(2^a\), regardless of the comparison.
  Doubling makes this operation well defined on the preceding residue class.
  The resulting 178,176 classes contain 169,921,878 positive candidate states below \(K\).
  The program then uses \(s_j=2r_j-(j+2)\). Just before step \(j\) the test
  \(2r_{j-1}\ge j\) means \(s_{j-1}\ge -1\).
  Thus update to \(2s_{j-1}-j\) if the test holds and to \(2s_{j-1}+j\) otherwise.
  The absorbing state at time \(j\) is \(-j-2\).

In both runs the final surviving state hit zero at index 4,558,298,126.
This bounds the indices of a representation. It says nothing about minimal length.
All state updates use 64-bit integers, and the run limits keep the intermediate
values far below their respective overflow thresholds. Timings and memory depend on the machine.

In the notation of [Borwein and Loring, §5](https://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf),
this also gives \(T_2(1{,}000{,}000{,}001)\le 4{,}558{,}298{,}127\).
In fact \(N+1\) is odd, so \(r\mapsto 2r\bmod(N+1)\) permutes the residues
\(0,\ldots,N\). Thus at index \(N+1\) all starting residues have been covered.
Their algorithm records twice the current remainder one step later.

## Reproduction

Run these commands in this directory. Each program reports PASS only when its
entire live set is empty. An insufficient cap is inconclusive.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o verify
./verify 1000000000 35000000000
c++ -std=c++17 -O3 -Wall -Wextra -pedantic signed.cpp -o signed
./signed 1000000020 5000000000
```

Original logs are in `run1b.txt` and `signed1b.txt`.
In the local Lean project, from the repository's `lean` directory, run

```sh
lake env lean ../output/erdos/261/Erdos261Reduction.lean
lake env lean ../output/erdos/261/Erdos261Block.lean
```

The reduction uses Mathlib. `finite_test` takes an arbitrary cutoff \(N\) and
number of steps \(d\), here \(d=4{,}558{,}298{,}126-N\).
The block file additionally needs the project's compiled `math.Thermal` module.
It specializes the thermal series identity at \(\log 2\), derives the exact tail,
and proves that taking the entire next block of length \(m\) works if and only if
\(n+m+2=2^{m+1}\). This recovers the known infinite family from part (i).
Both files were checked using Lean 4.33.0. The reported axioms were
`propext`, `Classical.choice`, and `Quot.sound`.

## Context

The residual method comes from [Borwein and Loring (1990)](https://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf).
[Tengely, Ulas and Zygadło (2020)](https://arxiv.org/abs/2008.01501)
checked through 10,000. [Yi Yu, public manuscript, §8](https://zenodo.org/records/25107538/files/main.pdf)
reports a check through one million using a criterion that also allows nongreedy choices.
These comparisons do not establish priority for the present finite bound.

## Further results

The [return computations and proof of the counting rule](returns/recurrence.md)
give at least 19 different finite decompositions for each starting value in the
verified range. They also certify at least 463,123 distinct infinite representations
of 1. A separate [research draft](erdos261-spacing.pdf) proves a lower bound
on how far the final index must extend for a set of starting values of density one.
