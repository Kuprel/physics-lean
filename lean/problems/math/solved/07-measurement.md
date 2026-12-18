# 7. Sharp measurements, binary decisions and dephasing

`measurement-disturbance`

## Repeatability and nondisturbance

Write $P_i$ for the mutually orthogonal projectors summing to $I$ and
$L_{ij}$ for the Kraus operators of outcome $i$, so
$\sum_j L_{ij}^*L_{ij}=P_i$. Compressing this equation by $I-P_i$
shows that $\sum_j\|L_{ij}(I-P_i)v\|^2=0$ for every vector $v$.
Thus $L_{ij}=L_{ij}P_i$. Repeatability says
$\sum_j L_{ij}^*P_iL_{ij}=P_i$. Subtracting gives a second sum of
squares, equivalent to $P_iL_{ij}=L_{ij}$. In particular each output
lies in the observed subspace.

Suppose the total adjoint fixes every Hermitian $X$ commuting with
each $P_i$. Compression by $P_i$ isolates one branch, giving
$\sum_j L_{ij}^* X L_{ij}=P_i X P_i$. Taking $X=P_i$ first proves
repeatability. Next take $X=P_i Y P_i$ for any Hermitian $Y$. It
commutes with all projectors. By the output support just proved the
left side equals $\sum_j L_{ij}^*Y L_{ij}$. Trace duality now gives
the Lüders branch $P_i\rho P_i$. For weight
$w_i=\operatorname{tr}(\rho P_i)>0$ divide by $w_i$ to obtain the
conditional state. Repeatability alone permits, for example, swapping
the first two basis states in a three-dimensional space after observing
the projector onto their span, with the other outcome fixing the third.

## The optimal binary test

Choose the first state on effect $0\le E\le I$. With $p,q>0$,
$p+q=1$, and $A=p\rho-q\sigma$, the error is
$p-\operatorname{tr}(AE)$. In an eigenbasis of $A$, the diagonal
entries of $E$ lie in $[0,1]$. Hence the maximum of
$\operatorname{tr}(AE)$ is $\sum_{\lambda>0}\lambda$, attained by
the positive spectral projection of $A$. This sum is
$(p-q+\|A\|_1)/2$, so the minimum error is $(1-\|A\|_1)/2$.

For zero error both $\operatorname{tr}(\rho(I-E))$ and
$\operatorname{tr}(\sigma E)$ must vanish. Taking positive square
roots writes these as squared Hilbert–Schmidt norms. Thus $E$ is
the identity on the support of $\rho$ and zero on the support of
$\sigma$. The supports are orthogonal. Conversely the support
projection of $\rho$ then distinguishes the states perfectly.

## Pure records

The isometry $|i\rangle\mapsto |i\rangle|r_i\rangle$ for unit records
multiplies $\rho_{ij}$ by $\langle r_j,r_i\rangle$ on tracing out the
record. The diagonal stays fixed, and the off-diagonal magnitude is
multiplied by $s=|\langle r_1,r_0\rangle|=e^{-\gamma t}$.

For the difference $D$ of the two rank-one record projectors,
multiplication gives $D^3=(1-s^2)D$ and
$\operatorname{tr}(D^2)=2(1-s^2)$. If $s=1$, $D=0$. Otherwise the
nonzero eigenvalues have magnitude $\sqrt{1-s^2}$ and there are
exactly two. The trace distance $\|D\|_1/2$ is therefore
$\sqrt{1-e^{-2\gamma t}}$ in both cases.

Lean proves [repeatability and the Lüders rule](../../../math/PureLuders.lean),
[the minimum error](../../../math/PureHelstrom.lean),
[the pure-record identity](../../../math/PureDephasing.lean) and
[normalization and support orthogonality](../../../math/MeasurementDisturbance.lean).
