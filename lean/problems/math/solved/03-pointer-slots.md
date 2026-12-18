# 3. Invariant pointer slots

`single-measurement-outcome`

Let $P_i=P_i^*=P_i^2$ be mutually orthogonal with $\sum_iP_i=I$, and
let $\Phi(X)=\sum_j K_j X K_j^*$ with $\sum_j K_j^* K_j=I$ on a
finite-dimensional space. Support in slot $P$ means $P\rho=\rho$.
For a positive matrix this also gives $\rho P=\rho$ by taking adjoints.

## Invariance

Suppose $P$ is invariant at all times. For $P\ne0$ apply the time-one
condition to the state $P/\operatorname{tr}P$. Then

$$
0=(I-P)\Phi(P)(I-P)=\sum_j B_j B_j^*,
\qquad B_j=(I-P)K_jP.
$$

Taking the trace gives a sum of squared Hilbert–Schmidt norms equal to
zero, so every $B_j=0$. For $P=0$ the same conclusion is immediate.

Conversely, if $(I-P)K_jP=0$ and $PX=X$, then
$PK_jX=PK_jPX=K_jPX=K_jX$. Thus $P\Phi(X)=\Phi(X)$.
Induction gives the assertion for every iterate, including zero. Apply
this argument separately to each slot.

## Unconditioned records

If all slots are invariant, inserting $\sum_kP_k=I$ to the right of
$P_iK_j$ leaves only $P_iK_jP_i=K_jP_i$. It follows that
$\Phi^*(P_i)=\sum_j K_j^*P_iK_j=P_i$. Hence for every $n$

$$
\operatorname{tr}(P_i\Phi^n(\rho)P_i)
=\operatorname{tr}(\rho P_i).
$$

These are exactly the diagonal probabilities of the pointer record.
For a positive matrix $\tau$, the probability in slot $i$ is
$\|\sqrt{\tau}P_i\|_{\rm HS}^2$. It vanishes exactly when $P_i\tau=0$.
Consequently all weights outside $k$ vanish exactly when $P_k\tau=\tau$.
Two strictly positive weights in distinct slots exclude this at every
iterate. This statement concerns the unconditioned state. Conditioning
on a particular outcome is a separate operation.

## Lean

[PurePointer](../../../math/PurePointer.lean) proves the equivalence,
commutation and conservation of weights.
[PointerRecords](../../../math/PointerRecords.lean) connects these to
the recorded branches of [Measurement](../../../math/Measurement.lean)
and proves the result simultaneously for the support and the readout.
