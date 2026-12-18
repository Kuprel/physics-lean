# 6. Equality under a channel and recovery on B

`strong-subadditivity`

Let $\rho,\sigma\ge 0$ be finite matrices with
$\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, equivalently
$D(\rho\Vert\sigma)<\infty$. Write $\rho'=\Phi(\rho)$ and
$\sigma'=\Phi(\sigma)$ for a trace-preserving completely positive map.
Write $\Phi^*$ for the trace adjoint and $P_T$ for the support projection
of $T$. All inverse roots are zero on the kernel. Define

$$
\mathcal R(T)=\sqrt{\sigma}\,\Phi^*
  \left((\sigma')^{-1/2}T(\sigma')^{-1/2}\right)\sqrt{\sigma}.
$$

## When the two relative entropies agree

For $0<t<1$ put
$$
F_t(X)=2\operatorname{Re}\operatorname{tr}(\rho X)-\operatorname{tr}\rho
 -(1-t)\operatorname{tr}(\rho XX^*)-t\operatorname{tr}(\sigma X^*X).
$$
The variational formula is $D(\rho\Vert\sigma)=\int_0^1\max_X F_t(X)\,dt/t$.
Indeed, in eigenbases $u_i,v_j$ with eigenvalues $p_i,q_j$, the maximizing
entry of $Y_t$ is
$p_i\langle u_i,v_j\rangle/((1-t)p_i+tq_j)$ when $q_j>0$.
For $q_j=0$ the support hypothesis gives $p_i\langle u_i,v_j\rangle=0$
and we choose zero. Each nonzero weighted term of the integral is
$$
p_i|\langle u_i,v_j\rangle|^2
\int_0^1\frac{p_i-q_j}{(1-t)p_i+tq_j}\,dt
=p_i|\langle u_i,v_j\rangle|^2(\log p_i-\log q_j).
$$
The normal equation $(1-t)\rho Y_t+tY_t\sigma=\rho$ gives the exact
loss at $X=Y_t+E$ by expansion,
$$
F_t(Y_t)-F_t(X)
=(1-t)\|\sqrt\rho E\|_{\rm HS}^2+t\|E\sqrt\sigma\|_{\rm HS}^2.
$$

The adjoint is unital and satisfies both Schwarz inequalities. Thus
$F'_t(Y'_t)\le F_t(\Phi^*Y'_t)\le F_t(Y_t)$, with primes indicating
the output pair. Support inclusion passes to the output by applying
$\Phi^*$ to positive tests of zero expectation. If the integrals agree,
both inequalities are equalities almost everywhere. The second square
in the loss gives $(\Phi^*Y'_t-Y_t)\sigma=0$ almost everywhere.

To pass to square roots, replace the multiplier in each $Y_t$ by
$f(p_i/q_j)$, assigning ratio zero when $q_j=0$, and call the resulting
matrix $Y(f)$. The linear map $L(f)=(\Phi^*Y'(f)-Y(f))\sigma$ depends
only on finitely many nonnegative ratios. We know $L(k_t)=0$ almost
everywhere for $k_t(x)=x/((1-t)x+t)$. Continuity at $t=1$ on this finite
set gives $L(x\mapsto x)=0$. For a ratio $a$, the identity
$$
(1-t)(x-a)k_t(x)=x-(t+(1-t)a)k_t(x)
$$
shows that $g\mapsto L((x-a)g)$ has the same property and depends on
one fewer ratio. For any $f$ vanishing at zero, write
$f(x)=b x+(x-a)g(x)$ with $b=f(a)/a$ for $a>0$ and $b=0$ for $a=0$.
Set $g(a)=0$ and use this identity to define $g$ elsewhere. Then
$g(0)=0$, so induction gives $L(f)=0$. Taking $f=\sqrt{\cdot}$ and
multiplying on the right by $\sigma^{-1/2}$ gives
$$
\Phi^*(B)\sqrt\sigma=\sqrt\rho,\qquad B=\sqrt{\rho'}(\sigma')^{-1/2}.
$$
Schwarz yields $\mathcal R(\rho')\ge\rho$. The trace is
$\operatorname{tr}(\rho'P_{\sigma'})=\operatorname{tr}\rho$.
The positive difference has trace zero and hence vanishes. Applying
this argument to $(\sigma,\sigma)$ also gives $\mathcal R(\sigma')=\sigma$.

For the converse, if $K_i$ are Kraus operators of $\Phi$, those of
$\mathcal R$ are $\sqrt\sigma K_i^*(\sigma')^{-1/2}$ and their squared
effects sum to $P_{\sigma'}$. Complete the map to a channel by adding
$T\mapsto \operatorname{tr}((I-P_{\sigma'})T)|a\rangle\langle a|$ for a
fixed unit vector. This term vanishes on both outputs. Data processing
in reverse now proves equality.

## The conditional information criterion

Take $\rho=\rho_{ABC}$, $\sigma=I_A\otimes\rho_{BC}$ and discard $C$.
The projection $I_A\otimes(I-P_{\rho_{BC}})$ has zero expectation,
so it annihilates $\rho$. Taking the trace against the logarithms gives
$D(\rho\Vert\sigma)=S(BC)-S(ABC)$ and
$D(\rho'\Vert\sigma')=S(B)-S(AB)$. Their difference is $I(A:C\mid B)$.

Each Petz operator factors as $I_A\otimes L_i$ by the tensor identities
for the roots and the Kraus operators of the partial trace. Complete
the map on $B$ alone as above. Its extra contribution on $\rho_{AB}$ is
positive and has trace zero because the uncompleted output already equals
$\rho_{ABC}$. Conversely, any channel on $B$ recovering $\rho_{ABC}$
also sends $\rho_B$ to $\rho_{BC}$ by tracing out $A$. It thus recovers
the reference as well. Data processing in both directions gives zero
conditional mutual information.

The Lean proofs are [the finite interpolation lemma](../../../math/ResolventSpan.lean),
[the square-root identity](../../../math/PetzEquality.lean),
[the channel criterion](../../../math/PetzChannel.lean) and
[the local recovery equivalence](../../../math/PetzMarkov.lean).
