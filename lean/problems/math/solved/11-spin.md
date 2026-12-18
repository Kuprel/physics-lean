# 11. The two Pauli–Lubanski identities

`particle-representation-equivalence`

Use $g=\operatorname{diag}(1,-1,-1,-1)$, and work in the convention
$\hbar=c=1$. The positive-energy orbit is parameterized by the existing
[Wigner mass shell](../../../math/Wigner.lean), whose defining quadratic
form has the opposite overall sign.

## Why the calculation reduces to the stabilizer

For a test vector $t$ let $X(p,t)$ be the real matrix determined by

$$
g(X(p,t)v,w)=\det[p,t,v,w].
$$

It is skew for $g$, kills $p$, and satisfies
$X(Lp,Lt)=LX(p,t)L^{-1}$ for every proper Lorentz frame $L$. This
fixes the orientation convention for the contraction $g(W,t)$. In
rotation and boost coordinates the matrix has angular part
$\mathbf p t^0-p^0\mathbf t$ and boost part $\mathbf p\times\mathbf t$,
where a boost has negative time-space entries.

At $p=Lk$ the induced action uses the little-group element
$L(\Lambda p)^{-1}\Lambda L(p)$. Its derivative at the identity along
$X$ is $L^{-1}(XL-dL_p(Xp))$. The orbital derivative of the wavefunction
also factors through $Xp$. For $X=X(p,t)$ both derivatives involving
$Xp$ vanish. Thus, writing the little-group differential as $-iD$,

$$
g(W(p),t)=D(L^{-1}X(p,t)L).
$$

Any linear extension of $D$ off the stabilizer gives the same answer.
The determinant identity transports this expression from $k$ to $p$.
Contracting the components with the metric proves invariance of
$W^2$ by $LgL^T=g$. In this computation the products of operators
stay in their original order.

## Massive orbit

For $k=(m,0,0,0)$ the time component is zero and the spatial components
are $mJ_x,mJ_y,mJ_z$. Write $C=J_x^2+J_y^2+J_z^2$. The three rotation
brackets imply that $C$ commutes with all the $J_i$ and that

$$
C=(J_x-iJ_y)(J_x+iJ_y)+J_z+J_z^2 .
$$

The nonzero highest vector of weight $s$ therefore belongs to the
$s(s+1)$ eigenspace. That space is invariant, hence is the entire
irreducible fiber. This gives $W^2=-m^2s(s+1)I$. No value of the
Casimir is assumed in the definition of the spin representation.

## Null orbit

For $k=(1,0,0,1)$ put $A=J_y+K_x$ and $B=-J_x+K_y$ before applying
$D$. Direct contraction gives

$$
g(W,t)=(t^0-t^3)D(J_z)+t^1D(B)-t^2D(A).
$$

The two rotation brackets with the translations are
$[D(J_z),D(A)]=iD(B)$ and $[D(J_z),D(B)]=-iD(A)$. In a helicity-$h$
fiber $D(J_z)=hI$, so both translations vanish. Raising the index
gives $W^\mu=hP^\mu$.

The boost constructions reach every point of both shells. If the
chosen boost has determinant $-1$, composition with the reflection of
the second spatial axis fixes the reference vector and corrects the
orientation. The final equalities act pointwise on arbitrary sections
of the orbit, for any choice of proper standard frames.

Lean proves the [rotation Casimir](../../../math/SpinCasimir.lean),
[oriented dual](../../../math/LorentzDual.lean),
[frame invariance](../../../math/PauliLubanski.lean),
[reference components](../../../math/LittleCasimirs.lean),
[stabilizer and representation identities](../../../math/LittleGenerators.lean)
and [identities on both shells](../../../math/PauliShell.lean).
