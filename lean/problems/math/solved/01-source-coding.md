# 1. The source coding threshold

`entropy-to-record-count`

Let $p$ be a probability mass function on a finite alphabet $D$. Use nats
for both entropy and rate. Write $P_n(w)=\prod_i p(w_i)$ and
$H=-\sum_{a:p(a)>0}p(a)\log p(a)$. A block code with $M$ messages
has fixed length, with $M\le e^{nR}$. Error means that the entire decoded
word differs from the input.

## Concentration

For $X\sim p$, the surprise $Z=-\log p(X)$ has mean $H$ and finite
variance $V$. Assign any finite value to $Z$ on the null symbols.
For $\delta>0$, put

$$
T_n=\{w:P_n(w)>0,\quad |{-\log P_n(w)}-nH|\le n\delta\}.
$$

Independence kills the cross terms in the second moment of
$\sum_i(Z_i-H)$, leaving $nV$. Chebyshev's inequality gives
$P_n(T_n^c)\le V/(n\delta^2)$ for $n\ge1$. Every word in $T_n$ has probability
between $e^{-n(H+\delta)}$ and $e^{-n(H-\delta)}$.

## One sequence above the threshold

Take $R>H$ and $\delta=R-H$. Since the probabilities sum to one,
$|T_n|\le\lfloor e^{nR}\rfloor$. Assign distinct messages to the
typical words and invert this assignment on its image. Map other
words to the first message, and decode unused messages to any fixed
word. This works even for empty $T_n$, since $R>H\ge0$. The error
is at most $V/(n(R-H)^2)$ and tends to zero.

## Every sequence below the threshold

With stochastic encoder $e(k\mid w)$ and stochastic decoder $d(w\mid k)$,
write $s(w)=\sum_k e(k\mid w)d(w\mid k)$ for conditional success.
Then $0\le s(w)\le1$ and
$\sum_w s(w)\le\sum_k\sum_w d(w\mid k)=M$. These inequalities also
hold after averaging over an independent shared random seed. Thus

$$
\sum_w P_n(w)s(w)
\le P_n(T_n^c)+e^{-n(H-\delta)}M
\le \frac{V}{n\delta^2}+ e^{-n(H-R-\delta)}.
$$

For $R<H$, set $\delta=(H-R)/2$. Success tends to zero, so error
tends to one. If only the limsup of $n^{-1}\log M_n$ is below $H$,
use any intermediate fixed $R$ from a sufficiently large length onward.
The proof makes no claim at equality.

## Lean

* [TypicalSubspace](../../../math/TypicalSubspace.lean) proves the variance,
  concentration and size estimates including zero-probability letters.
* [PureSourceCoding](../../../math/PureSourceCoding.lean) proves the packing
  estimate and the deterministic strong converse.
* [SourceCodingRate](../../../math/SourceCodingRate.lean) constructs the
  sequence of fixed-size encoders and decoders and treats stochastic kernels
  with a finite shared seed.
