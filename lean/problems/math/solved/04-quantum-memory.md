# 4. Entropic uncertainty with quantum memory

`conditional-entropy`

Let $\rho$ be a density matrix on $A\otimes B$, with $A,B$ finite
dimensional and $d=\dim A\ge 1$. Use natural logarithms. For a basis
$X=(x_i)$ of $A$ put $P_i=|x_i\rangle\langle x_i|\otimes I_B$ and
$\mathcal X(\rho)=\sum_i P_i\rho P_i$. This is the classical outcome
register with memory, expressed in the $X$ basis. Its blocks are
$B_i=(\langle x_i|\otimes I)\rho(|x_i\rangle\otimes I)$, so
$\sum_iB_i=\rho_B$. Thus
$H(X|B)=S(\mathcal X\rho)-S(\rho_B)$. Define $\mathcal Z$ analogously.

## Two comparisons

Write $D$ for relative entropy, with value $+\infty$ for a support
failure. A vector in $\ker(\mathcal X\rho)$ satisfies
$\sum_i\|\sqrt\rho P_i v\|^2=0$, hence $\rho v=0$. Since
$\log(\mathcal X\rho)$ on its support is block diagonal, taking the
trace against it is unchanged by pinching. Consequently

$$
D(\rho\Vert\mathcal X\rho)=S(\mathcal X\rho)-S(\rho).
$$

Set $c=\max_{i,j}|\langle x_i,z_j\rangle|^2$. Each column of squared
overlaps sums to one, so $c>0$. In block $j$ of $\mathcal Z\mathcal X\rho$
one finds $\sum_i|\langle z_j,x_i\rangle|^2 B_i\le c\rho_B$. This is
an operator inequality since every $B_i$ is positive. Hence

$$
\begin{aligned}
S(\mathcal X\rho)-S(\rho)
&\ge D(\mathcal Z\rho\Vert\mathcal Z\mathcal X\rho)\\
&\ge D(\mathcal Z\rho\Vert c I_A\otimes\rho_B)\\
&= -S(\mathcal Z\rho)-\log c+S(\rho_B).
\end{aligned}
$$

The first step uses data processing under $\mathcal Z$. The second
uses antitonicity in the reference operator. To see the sign directly,
in the integral variational formula for $D(T\Vert R)$, increasing $R$
by $E\ge 0$ changes each quadratic test at $0<t<1$ by
$-t\operatorname{tr}(E Y^*Y)\le0$. The maximum and integral can
therefore only decrease. The support inclusion persists since
$\ker(R+E)\subseteq\ker R$. The last equality follows from the
partial trace and $\log(c\lambda)=\log c+\log\lambda$ for each positive
eigenvalue of $\rho_B$. The zero eigenspaces carry no weight.
Rearranging proves

$$
H(X|B)+H(Z|B)\ge -\log c+H(A|B).
$$

## Attainment

For a pure state with $\rho_A=I_A/d$, the nonzero Schmidt weights
are all $1/d$. Therefore $S(\rho_B)=\log d$, $S(\rho)=0$, and every
rank-one basis measurement has $d$ pure conditional states with equal
weights. The pinched state has entropy $\log d$ in either basis.
Consequently each conditional outcome entropy vanishes. If the bases
are mutually unbiased, $c=1/d$ and the right side also vanishes.
For example take $B$ a copy of $A$, the unit vector
$d^{-1/2}\sum_j |j\rangle|j\rangle$, and the coordinate and discrete
Fourier bases. Orthogonality of the latter follows by summing a finite
geometric progression.

## Lean

[PinchingEntropy](../../../math/PinchingEntropy.lean) proves the
support, reference-order and pinching identities using the
[variational formula](../../../math/RelativeEntropy.lean).
[ScaledEntropy](../../../math/ScaledEntropy.lean) computes the scaled
reference term and the entropy of a multiple of a projection.
[BasisPinching](../../../math/BasisPinching.lean) proves the block
bound for any two unitaries whose columns give the bases.
[EntropicUncertainty](../../../math/EntropicUncertainty.lean) combines
these with [data processing](../../../math/QuantumChannels.lean)
and proves attainment for every maximally entangled input and mutually
unbiased pair.
