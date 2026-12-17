# Local reconstruction of the two-dimensional quartic field

For every sufficiently small positive coupling, the two-dimensional Wick-ordered quartic interaction gives a local Hermitian scalar field with a unique vacuum up to phase, an invariant mass gap of at least $1/16$ in the reference units, and a nonzero connected four-point function. The coupling interval is independent of the volume and lattice spacing.

The original task named `charged-scalar-field` asks for the interacting model in one space and one time dimension. Its interaction is $\lambda:\!\phi^4\!:$ for a single real field. Complex test functions in step 4 smear that same field. The [free charged field](FromAxioms/ScalarField.lean) in three space dimensions has separate particle and antiparticle modes.

We use [cutoff removal](FromAxioms/BulkRotation.lean), [reflection positivity](FromAxioms/SchwingerPositive.lean), a [separated fourth cumulant](FromAxioms/SchwingerBoxes.lean) and the [transfer bounds](FromAxioms/ScalarHamiltonian.lean). The argument passes from these results to fields on a common dense domain. In particular, local commutation needs an estimate at **one closed imaginary gap**. An estimate that diverges as the smallest gap tends to zero would be insufficient at that step.

The main theorem is [ChargedScalarField.construction](FromAxioms/ChargedScalarField.lean). Its [field axioms](FromAxioms/ScalarAxioms.lean) refer to the operators on their common domain. The [audit](CheckChargedScalar.lean) reports the logical dependencies of 83 named results. It also checks the imported project declarations and fails if it finds a project axiom or a logical dependency beyond `propext`, `Classical.choice` and `Quot.sound`.

To build the theorem and run the audit from the `lean` directory, use

```sh
lake build FromAxioms.ChargedScalarField
lake env lean CheckChargedScalar.lean
```

## Conventions and input

Write $\lambda$ for the positive coupling, $S$ for the limiting real state, $\Phi(F)$ for an ordinary Euclidean smearing and $\theta$ for time reflection. Take the common interval furnished by [SchwingerLocal](FromAxioms/SchwingerLocal.lean). In particular, $2\lambda$ is within the uniform clustering radius. The plane has coordinates $(t,x)$, with the time coordinate first. All tests $F$ are real Schwartz functions on the plane. Hilbert spaces are complex, with the inner product linear in its second argument. Positive energy corresponds to $U(t)=e^{-itH}$.

For clarity, the regulator at level $n$ is the periodic square grid with $(n+1)^2$ sites on each axis and spacing $h=1/(n+1)$. Thus its side length tends to infinity as the spacing goes to zero. The Gaussian precision is $P=h^2 I+\nabla^*\nabla$. If $c_p=(P^{-1})_{pp}$, give the Gaussian measure the normalized weight
$$
 Z^{-1}\exp\left(-\lambda\sum_p w_p(\phi_p^4-6c_p\phi_p^2+3c_p^2)\right).
$$
Here $0\le w_p\le h^2$ and the full interaction has $w_p=h^2$. Stability at each cutoff follows by writing the Wick polynomial as $(\phi_p^2-3c_p)^2-6c_p^2$. An admissible sequence of profiles eventually takes the value $h^2$ throughout each fixed physical window. The [exterior estimate](FromAxioms/RegionProducts.lean) and [limit under exhaustion](FromAxioms/BulkRotation.lean) ensure that these choices have the same limiting product moments. The [Euclidean distributions](FromAxioms/SchwingerAxioms.lean) extend these product limits to joint Schwartz tests and satisfy reflection positivity, Euclidean invariance and clustering.

The choice of coupling is quantitative. Let $r$ and $a$ be the positive [clustering radius and rate](FromAxioms/UniformClustering.lean), let $L$ be the nonnegative constant `SmearFourth.loss`, and put $b=(1/90)^4/9^3$. Choose
$$
 \varepsilon=\min\left\{\frac r2,\frac{1}{7290a},\frac{12b}{L+1}\right\}.
$$
On the fully interacting tori, sample the fixed smooth probe of [PositiveSmear](FromAxioms/SmearFourth.lean) for $n\ge2$. Its weights obey $0\le f_i\le h^2$ and $\sum_i f_i\le9$. The free variance is at least $1/45$. For $0<\lambda\le\varepsilon$ each two-point entry changes by at most $\lambda a$, so the interacting variance is at least $1/45-81\lambda a\ge1/90$. Write $d_i=\sum_j f_j\mathbb E_\lambda(\phi_i\phi_j)$. Two applications of Cauchy–Schwarz give $\sum_i h^2 d_i^4\ge b$. The [fourth cumulant estimate](FromAxioms/SmearFourth.lean) for the same probe therefore gives
$$
 C_{4,n}\le -24\lambda\sum_i h^2 d_i^4+L\lambda^2\le -12b\lambda<0.
$$
The margin survives passage to the limit. On compactly supported joint tests the [negative of the fourth cumulant](FromAxioms/SchwingerDefect.lean) is a positive functional bounded by a constant times the $L^1$ norm. Removing sufficiently small neighborhoods of the equal-time hyperplanes therefore leaves the cumulant strictly negative. Cover the remaining compact support by finitely many products of smooth bumps in disjoint time intervals and dominate the test by a positive multiple of their sum. At least one product has strictly negative cumulant. This supplies the [ordered probes](FromAxioms/SchwingerBoxes.lean) used in step 9.

The input transfer space $K$ has a vacuum $\Omega$ and commuting evolutions $e^{-sH}$ for $s\ge 0$ and $U(t)$ for $t\in\mathbb R$. For real positive-time packets the vectors satisfy
$$
  \langle [a],[b]\rangle=S((\theta a)b),\qquad
  e^{-sH}[a]=[T_s a].
$$
Here $T_s$ moves a packet into the future. The pairing extends conjugate-linearly in the first argument and linearly in the second. On $\Omega^\perp$ the Hamiltonian is bounded below by $1/16$. There is a separate space obtained by completing the **ordered** Euclidean test functions of all degrees. We will identify this latter space with the cyclic field space inside $K$.

## 1. A time slice with spatial smearing

At mesh size $h=1/(n+1)$ let $g_j$ be real numbers with $|g_j|\le M(1+|x_j|)^{-2}$. Define
$$
 R_i(v)=h\sum_j g_j v_{ij},\quad
 G=h\sum_j g_j^2,\quad
 E(v)=h^2\sum_p v_p^2+\sum_e(\nabla_e v)^2 .
$$
The last sum is the edge energy and $\nabla_e$ is an unscaled difference. Cauchy–Schwarz on a row gives $h\sum_i R_i^2\le G E(v)$. Cauchy–Schwarz on the row differences gives $\sum_i(R_{i+1}-R_i)^2\le hG E(v)$. Telescoping along the segment in lattice coordinates gives
$$
 |R_j-R_i|^2\le |t_j-t_i|G E(v).
$$
Average $R_i^2\le 2 R_{i+k}^2+2(R_{i+k}-R_i)^2$ over $0\le k<n+1$, following the periodic lattice. This yields $R_i^2\le4G E(v)$. The estimates also hold on the smallest torus. See [SliceEnergy](FromAxioms/SliceEnergy.lean).

Suppose $|f\cdot v|^2\le a E(v)$ and put $u=P^{-1}f$, with $P$ the mass-one precision matrix. Then $E(u)=f\cdot u\le a$ by the dual estimate at $u$. The interacting two-point equation for $D$ reads
$$
 \sum_i f_iD_{ij}=u_j-4\lambda\sum_i h^2 u_i R_{ij}^{\rm Wick}.
$$
The [remainder bound](FromAxioms/SliceEquation.lean) gives $\sum_i h^2 |R^{\rm Wick}_{ij}|^2\le C_\lambda$ uniformly in $j,n$. Contract against $f_j$ and apply Cauchy–Schwarz to the remainder to obtain
$$
 \mathbb E_\lambda[(f\cdot\phi)^2]\le
 a+4\lambda \sqrt{a C_\lambda}\sum_j |f_j|.
$$
For one row one can use $a=16M^2$ and $\|f\|_1\le 4M$. For the difference of two rows the corresponding bounds are $4M^2 |t_j-t_i|$ and $8M$. In particular, the variance of the difference tends uniformly to zero with the time separation. For nonnegative coefficients use the Gaussian moment recursion. Decomposing a signed smearing into positive and negative parts yields, with a constant depending only on $\lambda,M$,
$$
 \mathbb E_\lambda[|R_i|^{2k}]\le 2(C_{\lambda,M}k)^k,\qquad k\ge 1 .
$$
This is the order dependence used below. Finiteness of each moment by itself would give less information.

Pass to the same limiting state as for the original fields. A spatial profile $g$ means the physical smearing $g(x)/(1+|x|)^2$, with $g$ bounded and continuous. The resulting $X_s(g)$ is independent in all pairings of the choice of rows approaching $s$. Indeed, the difference has vanishing second moment and the other factor has finite second moment. For a test $F$ set
$$
 q_sF(x)=(1+|x|)^2F(s,x),\qquad X_s(F)=X_s(q_sF).
$$
The map $(s,F)\mapsto q_sF$ is jointly continuous in the supremum norm. Translation in time carries slices into slices in all state pairings, and reflection fixes the slice at zero. For any fixed observable $a$, and $F$ compactly supported in time,
$$
 S(\Phi(F)a)=\int_{\mathbb R} S(X_s(F)a)\,ds.
$$
To see the passage from the mesh to this integral, take a row maximizing the absolute discrepancy in the compact time interval. Its times have a limit along the state filter. The row-difference estimate, continuity of $q_sF$ and Cauchy–Schwarz give zero limiting discrepancy on those rows, hence uniformly. The remaining sum is a Riemann sum of a continuous function. These steps are proved in [SliceField](FromAxioms/SliceField.lean) through [SliceIntegral](FromAxioms/SliceIntegral.lean).

Let $\rho_{s,r}$ be a nonnegative smooth probability density supported in $[s,s+r]$, nonzero only in its interior. For $s\ge0$ the test $\rho_{s,r}F$ is a positive-time packet, including when $s=0$. The disintegration identity and $2uv\le u^2+v^2$ give
$$
 S\big(((\Phi(\rho_{s,r}F)-X_s(F))a)^2\big)
 \le\int \rho_{s,r}(u) S\big(((X_u(F)-X_s(F))a)^2\big)\,du\longrightarrow0.
$$
Continuity here follows by Cauchy–Schwarz and the uniform higher moments. Approximate one factor at a time, absorbing the other factors into $a$. This gives a multiplicatively closed class of positive-time sources. The reflected norm is at most the state $L^2$ norm, so these approximations give actual vectors in $K$. All their pairings and the forward heat action follow by limits. See [SliceApprox](FromAxioms/SliceApprox.lean), [SliceSources](FromAxioms/SliceSources.lean) and [SliceLift](FromAxioms/SliceLift.lean).

## 2. Analytic words and a uniform bound

Use time-zero profiles $g=q_0F$. Their space is a real normed subspace of the bounded continuous functions. Every $q_sF$ belongs to it by time translation. Clip $X_0(g)$ at $N=2^n$. The reflected contraction for a bounded insertion, rescaled by $N$ and compressed into $K$, gives $B_n(g)$ of norm at most $4N$. On the positive sources constructed above its error satisfies
$$
 N^k\|B_n(g)[a]-[X_0(g)a]\|
 \le \sqrt{S(X_0(g)^{4(k+1)})+S(a^4)}.
$$
Indeed $N^{2k}|\operatorname{clip}_N(x)-x|^2\le |x|^{2(k+1)}$. The projection has norm at most one, and the product on the right is estimated by $2uv\le u^2+v^2$. See [SliceInsertion](FromAxioms/SliceInsertion.lean).

In a word of length $l$ let each gap $\zeta_j$ be a variable in the lower half-plane or identically zero. Variables may be repeated. Form the bounded-operator approximants
$$
 V_n(\zeta)=
 e^{-i\zeta_1H}B_n(g_1)\cdots
 e^{-i\zeta_lH}B_n(g_l)\Omega .
$$
Each is holomorphic in the variable gaps and continuous up to their real boundary. Its norm there and in the tube is at most $4^l 2^{rn}$ with $r=l+1$. On imaginary gaps $-is_j$, $s_j\ge0$, the target $V_{\rm E}(s)$ is the positive source with the fields at the cumulative times $s_1,\ldots,s_1+\cdots+s_l$. An induction over the word gives
$$
 \|V_n(-is)-V_{\rm E}(s)\|
 \le C\,[M(k+1)]^{d(k+1)/2}\, 2^{-rnk}\qquad(k\ge0).
$$
All constants are uniform in the nonnegative times and in bounded profile balls. For the induction, bound a fixed moment of a product of sources by the sum of doubled moments of its two factors. Translation preserves moments. The next clipped insertion multiplies the previous error by at most $4N$, so increase the decay exponent of the induction hypothesis by one before applying it. The only moment whose order grows with $k$ in the new error is that of a single row. Its bound from step 1 has exactly the displayed type. This gives [SliceChain.rapid](FromAxioms/SliceChain.lean).

Here is why these estimates control complex gaps. Apply the three-lines inequality to a unit linear functional on $V_{n+1}-V_n$. For $\tfrac12\le a<1$, assume every variable has $|\arg(i\zeta_j)|<a\pi/2$. Use the simultaneous strip path
$$
  w\longmapsto -i|\zeta_j|\exp(i w\arg(i\zeta_j)/a).
$$
It takes the left edge to imaginary gaps and takes $a$ to $\zeta$. Use the Euclidean estimate on the left edge and the operator bound on the right. Choose an integer $k$ with $a+\tfrac12\le k(1-a)$ and $(k+1)(1-a)\le 2$. For instance take the ceiling of $(a+1/2)/(1-a)$. The power of $2^{rn}$ is then at most $-1/2$, and the cost raised to $1-a$ is at most $(2M/(1-a))^d$. Taking the supremum over the functionals gives
$$
 (1-a)^d\|V_{n+1}(\zeta)-V_n(\zeta)\|\le C'2^{-n/2}.
$$
When $0<y\le1$ and $-\operatorname{Im}\zeta_j\ge y$, one can take $1-a=y/(4(1+\|\zeta\|_\infty))$. Thus the increments converge normally in the tube, with
$$
 y^d\|V(\zeta)\|\le B(1+\|\zeta\|_\infty)^d.
$$
An identically zero gap never entered the sector condition. This distinction will allow equal-time insertions. See [VectorTube](FromAxioms/VectorTube.lean) and [SliceTube](FromAxioms/SliceTube.lean).

All linear identities needed for the limit can be checked on the imaginary axes. Indeed, a holomorphic scalar function vanishing there is zero by one-variable uniqueness in each variable in turn. Test against fixed vectors to obtain vector identities. This proves real multilinearity in the profiles and independence of representatives. It also permits moving an insertion at gap zero from one side of a scalar product to the other. Use the reflected variables $-\overline\zeta$ on the conjugate-linear side to keep the scalar product holomorphic. On the imaginary axes the identity follows from reflection at zero and commutativity of the Euclidean fields. See [SliceSplit](FromAxioms/SliceSplit.lean) and [SliceLinear](FromAxioms/SliceLinear.lean).

## 3. Tempered limits and positivity

For $k$ insertions write $z=(z_0,\ldots,z_{k-1})$ for the absolute complex times. Use the tube
$$
 \mathcal T_k=\{0<-\operatorname{Im}z_0<\cdots<-\operatorname{Im}z_{k-1}\}.
$$
Let $\Psi(z,g)$ be the preceding analytic vector with gaps $z_0,z_1-z_0,\ldots,z_{k-1}-z_{k-2}$, and $M(z,g)=\langle\Omega,\Psi(z,g)\rangle$. The latter is unchanged by a common complex time shift whenever both configurations belong to the tube. This follows at the approximant level because the first evolution acts against the fixed vacuum. At $z=-is$ we have
$$
 M(-is,g)=S\Big(\prod_i X_{s_i}(g_i)\Big).
$$
The profile dependence is continuous multilinear by the estimate on the unit balls and rescaling. All momenta and fields below concern this same family $M$.

To take a boundary value choose $v_i=i+1/2$. Write $q_tF=(q_{t_i}F_i)_i$ and
$$
 J_y(F)=\int_{\mathbb R^k}\Psi(t-iyv,q_tF)\,dt .
$$
The sections obey $\|q_sF_i\|\le p_m(F_i)(1+|s|)^{-m}$, where $p_m$ is a continuous Schwartz seminorm. With $m$ larger than the polynomial growth exponent plus the dimension, the bound in step 2 gives absolute Bochner integrability for $y>0$ small and $\|J_y(F)\|\le A(F)y^{-d}$. The same holds for every tuple with time derivatives in any slots.

One can use the same argument for a Hilbert-valued or scalar kernel $K(t,y)$ with this bound, measurable dependence transverse to $v$, and holomorphic dependence on $w$ through $K(t+\operatorname{Re}w\,v,-\operatorname{Im}w)$. The integral is holomorphic in $w$ for small positive depth by local domination and the Cauchy estimate. Change variables in $t$ to move horizontal translations onto $F$. Multilinearity and differentiation of translated Schwartz functions give
$$
 \frac{d}{dy}J_y(F)=\sum_i i_{\mathbb C}\,v_i\, J_y(F_0,\ldots,\partial_t F_i,\ldots,F_{k-1}),
 \qquad i_{\mathbb C}^2=-1 .
$$
In particular this calculation requires no transverse derivative of $K$. See [TimeKernel](FromAxioms/TimeKernel.lean) and [TimeTransport](FromAxioms/TimeTransport.lean).

Put $y=b^2$, $0<b\le1$. Start with a bound of order $b^{-2d}$. Whenever all tested integrals have a bound of order $b^{-m}$ for $m\ge 2$, the derivative in $b$ has a bound of order $b^{1-m}$, by the same estimate on differentiated tests. Bounding the derivative by a constant times $b^{-m}$ and integrating back from 1 improves the original order to $b^{1-m}$. After iteration, order $b^{-1}$ suffices to make the actual derivative bounded. Completeness now gives
$$
 J_0(F)=\lim_{y\downarrow0}J_y(F),\qquad
 \|J_y(F)-J_0(F)\|\le A'(F)\sqrt y .
$$
The control $A'$ is continuous in the tests because only finitely many continuous seminorm bounds enter. With a common polynomial estimate for a family of kernels the control can be chosen uniformly in the extra parameter. Continuity at positive depth then gives joint continuity down to zero. These are the [vector boundary estimate](FromAxioms/VectorEdge.lean) and [its application to time integrals](FromAxioms/TimeBoundary.lean).

For a list $F$, put $[F]=J_0(F)$ and $W(F)=\langle\Omega,[F]\rangle$, with $[\varnothing]=\Omega$. At each positive depth the product of two integrated vectors has the identity
$$
 \langle J_y(F),J_y(G)\rangle=
 \langle\Omega,J_y(F^{\mathrm{rev}}\mathbin{+\!\!+}G)\rangle .
$$
To verify it, first take the scalar product before integrating, conjugate and reverse the first string, then shift both strings by $-i\,|F|\,y$. The speeds $j+1/2$ make the concatenated list have exactly the correct depths. The evolution law joins consecutive gaps. The zero-gap transfer identity in step 2 moves each successive insertion to the other side. The integrands are absolutely integrable, and the change of real coordinates is a permutation followed by concatenation. This proves [TimeGram](FromAxioms/TimeGram.lean). Passing to the norm limit gives
$$
 \langle [F],[G]\rangle=W(F^{\mathrm{rev}}\mathbin{+\!\!+}G).
$$

## 4. The domain and the field

Form finite complex linear combinations of lists with the preceding Gram matrix. Its null space consists of the vectors orthogonal to every list, by positivity. Prepending a real test $f$ is symmetric for this form, hence preserves the null space. It descends to a complex-linear endomorphism $\phi(f)$ on the quotient $D$, with real-linear dependence on $f$. Complete $D$ to $\mathcal H$. The image of the empty word is a unit vector. Every word is an actual product $\phi(f_1)\cdots\phi(f_k)\Omega$, and their span is dense. The map sending the class of a word to $[F]\in K$ is an isometry. This gives continuity of $f\mapsto\phi(f)\xi$ for every $\xi\in D$ by step 3, as well as joint continuity of every multilinear vacuum moment. The use of real tests records the Hermitian field convention.

For a complex Schwartz test $h=f+ig$ use $\phi_{\mathbb C}(h)=\phi(f)+i\phi(g)$. Taking the real and imaginary parts is continuous for the Schwartz topology, commutes with pullback by every spacetime motion and preserves vanishing on open sets. Thus the extension is a complex-linear distribution, and covariance and locality for real tests give the same statements for complex tests. Symmetry on real tests gives
$$
 \langle \phi_{\mathbb C}(h)\xi,\eta\rangle
 =\langle\xi,\phi_{\mathbb C}(\overline h)\eta\rangle,\qquad \xi,\eta\in D .
$$
The adjoint of $\phi_{\mathbb C}(\overline h)$ therefore gives a closed extension of $\phi_{\mathbb C}(h)$. See [ScalarComplex](FromAxioms/ScalarComplex.lean).

For a real $f$, regard $\phi(f)$ as an operator from $D$ into $\mathcal H$. Symmetry on $D$ implies that every vector in $D$ lies in the domain of its Hilbert space adjoint and that the two operators agree there. The adjoint is closed since $D$ is dense. It provides a closed extension, which proves [closability](FromAxioms/ScalarAxioms.lean). All products in the argument act on the original invariant domain.

The Gram identity also means that locality can be tested with arbitrary lists on both sides of two adjacent fields. One must prove the exchange identity with these surrounding fields present. The two-point function alone would not settle it. See [TimeWords](FromAxioms/TimeWords.lean), [WightmanDomain](FromAxioms/WightmanDomain.lean) and [TimeRealization](FromAxioms/TimeRealization.lean).

## 5. From Euclidean rotations to boosts

Write $M_j(z;B)$ for $M$ with the physical profile in slot $j$ replaced by $B$ applied to that profile. The other profiles remain fixed. In this notation $X$ means multiplication by $x$ and $\partial_x$ differentiates the physical spatial smearing, before application of its weight. The identity we need is
$$
 \sum_j\big(\partial_{z_j} M_j(z;X)-z_j M_j(z;\partial_x)\big)=0 .
$$

Start with a tuple of spacetime tests supported in disjoint, strictly ordered positive Euclidean time intervals. Rotation invariance of the Euclidean moment gives zero for the sum of variations by $x\partial_s-s\partial_x$. The orbit is differentiable in Schwartz topology, as follows by differentiating the linear coordinate action and estimating the remainder in each Schwartz seminorm. In the term differentiated in time, hold all other fields fixed. Disintegrate that slot and integrate by parts in $s_j$. Because $z_j=-i s_j$, the result is
$$
 i\,\partial_{z_j}M_j(-is;X)-s_j M_j(-is;\partial_x).
$$
The cutoffs in time eliminate the endpoint terms. More explicitly, multiply each test by a narrow, normalized smooth time bump about the selected $s_j$ and differentiate the whole product in that slot. Integration by parts removes the bump derivative as well as the derivative of the original section. Successively localizing the slots yields the displayed identity at the selected times. The continuity of the partials used here follows from the Cauchy formula on small coordinate circles inside the tube, with the uniform bound of step 2. See [SharpRotation](FromAxioms/SharpRotation.lean) and [SharpWard](FromAxioms/SharpWard.lean).

To keep the profiles fixed while the Euclidean times vary, translate each representative in time by the difference between the desired and the original section time. This preserves the chosen spatial section and its spatial derivative. The holomorphic identity on the imaginary slice extends to the whole tube. For example, through $z=a-ib$ use the line $w\mapsto -ib+wa$. The part of its parameter domain over the tube is convex, and the identity holds on an imaginary segment about zero. This proves [SharpBoost.identity](FromAxioms/SharpBoost.lean).

Now let $z=t-is$ and use the profiles $q_tF$. Define $J_j(t)$ to be the moment with the $j$th test replaced by $xF_j$. Including the derivative of the profile itself gives
$$
 \sum_j\partial_{t_j}J_j(t)
 =
 \sum_j M\big(t-is,q_t(F[j\leftarrow (x\partial_t+t\partial_x)F_j])\big)
 -i\sum_j s_j M\big(t-is,q_t(F[j\leftarrow\partial_xF_j])\big).
$$
Each derivative is in its own coordinate only. At fixed strict depths, Cauchy estimates and decay of the sections give integrability and zero flux at infinity. Integrate and take $s=yv$ with $y\downarrow0$. The last sum tends to zero by step 3 since it has an extra factor $y$. Thus the sum of the infinitesimal boost variations of $W$ vanishes. Apply this relation at each point of the one-parameter boost orbit. Its derivative is zero everywhere, so $W$ is invariant under finite boosts. See [TimeVariation](FromAxioms/TimeVariation.lean) and [TimeBoost](FromAxioms/TimeBoost.lean).

A common translation of all the test times corresponds to $U(t)$ on word vectors by the evolution law and a change of variables. Consequently the vacuum moments are time-translation invariant. Conjugating by a nonzero boost gives another independent translation direction. The two directions span the plane, giving full translation invariance. The proper orthochronous Poincaré group therefore acts on the Gram quotient by applying the transformed tests in every slot. The action preserves the inner product, extends unitarily, fixes the vacuum and intertwines the fields on $D$. Continuity on words follows from the test topology and hence extends to every vector. See [PlanePoincare](FromAxioms/PlanePoincare.lean) and [TimeCovariance](FromAxioms/TimeCovariance.lean).

## 6. The closed gap and local commutation

Fix two adjacent slots $i,j=i+1$, leaving the arbitrary other slots in place. Put $e_l=0$ through slot $i$, $e_l=1$ from slot $j$ onwards. Write $v'=v-e$. The depths
$$
 s=yv'+\delta e
$$
give every internal gap width $y$ except the central one, of width $\delta$. In particular $v'_i=v'_j$. We first hold $y>0$ fixed.

Split the analytic word at the central gap. The reversed left and forward right half-words have first gap identically zero, and all their remaining gaps have depth $y$. The moment is
$$
 \big\langle L_y,\ e^{-i(t_j-t_i-i\delta)H} R_y\big\rangle .
$$
This identity follows by moving the splitting point with the semigroup law and using step 2. In this formula every half-word bound is independent of $\delta$, and the middle operator has norm at most one. The expression is jointly continuous down to $\delta=0$ by strong continuity, and at $t_i=t_j$ the middle operator becomes the identity there. The two insertions at that cut can be exchanged by the reflection identity at zero and commutativity of the original time-zero algebra. Equivalently, check the identity on Euclidean gaps in the two half-words and then use analytic uniqueness. See [OrderHalf](FromAxioms/OrderHalf.lean), [OrderFactor](FromAxioms/OrderFactor.lean) and [OrderBounds](FromAxioms/OrderBounds.lean).

The two indicators $1_{t_i<t_j}$ and $1_{t_j<t_i}$ are invariant under real translations in the direction $v'$. Multiply the kernel by each indicator **before** taking the boundary. The transport proof in step 3 applies with velocity $v'$ because it differentiates only in that direction. At $\delta=0$ holomorphy along the direction follows by locally uniform convergence from $\delta>0$. The uniform half-word estimate supplies a common bound for the parameter $\delta$. The resulting two continuous multilinear forms $B_<,B_>$ at $(y,\delta)=(0,0)$ are therefore the same along $\delta=0$ and along $\delta=y$. On the latter path we have the original depths. No multiplication of a limiting distribution by a discontinuous indicator is used. See [OrderKernel](FromAxioms/OrderKernel.lean) and [OrderWindow](FromAxioms/OrderWindow.lean).

Let $\sigma$ swap the two adjacent slots. The retarded difference is
$$
 R(F)=B_<(F)-B_>(F\circ\sigma).
$$
Apply the divergence identity of step 5 to the two terms at $y,\delta>0$. Relabel the second term by $\sigma$ so both integrations are over $t_i<t_j$. Integration along each coordinate gives only the flux through the common face $t_i=t_j$. In the two normal components the extra $x$ multiplies the same test after relabeling. As $\delta\downarrow0$ the face values agree by the exchange at zero just proved. The uniform half-word estimates times Schwartz decay dominate the integrals on that face. Thus the difference of the fluxes tends to zero at fixed $y$. In the remaining volume terms take $y\downarrow0$. The terms with factors $s_l$ vanish by the uniform boundary estimate. Hence $R$ has zero total boost variation and is boost invariant. See [TimeOrder](FromAxioms/TimeOrder.lean), [OrderFlux](FromAxioms/OrderFlux.lean) and [OrderBoost](FromAxioms/OrderBoost.lean).

If the first of the two supports lies strictly earlier than the second, the diagonal path $\delta=y$ gives $R(F)=W(F)-W(F\circ\sigma)$. In reverse order $R(F)=0$. For a pair of spacelike separated points, $|\Delta t|<|\Delta x|$ gives two boosts that put the points into opposite time orders. The inequalities persist on sufficiently small neighborhoods. Invariance of both $R$ and $W$ proves exchange on such products.

For compact spacelike separated supports a finite cover of their product gives a common admissible diameter for small pieces. If exchange failed on the original tests, additivity and a finite smooth decomposition in the first slot would retain a nonzero difference on some small piece. Repeat in the other slot to contradict the preceding result. Compact truncations converging in Schwartz topology preserve the support inclusions, so continuity removes compactness. By the Gram identity every matrix element on the word domain of the commutator vanishes. The domain is invariant and dense, hence the commutator vanishes on it. See [OrderSeparated](FromAxioms/OrderSeparated.lean), [PlaneSeparation](FromAxioms/PlaneSeparation.lean), [PlaneFocus](FromAxioms/PlaneFocus.lean) and [TimeLocality](FromAxioms/TimeLocality.lean).

## 7. Identification of the physical space

The spatial profiles used here form a separable space. Indeed, compact truncations of a representative converge in the supremum norm after sectioning. For profiles supported in $[-n,n]$ restriction embeds this metric space isometrically in $C([-n,n],\mathbb R)$. It follows that the closed linear span $\mathcal K$ of the tube vectors $\Psi(z,g)$ is separable, by joint continuity and the countable choice of degrees. The integrated vectors and their limits lie in $\mathcal K$, so the cyclic realization from step 4 is separable. See [TimeSeparable](FromAxioms/TimeSeparable.lean).

In fact the image of $\mathcal H$ equals $\mathcal K$. Suppose $Y$ is orthogonal to all real-time words. For each tuple $F$ use the function
$$
 P_{Y,F}(w)=\int\langle Y,\Psi(t+wv,q_tF)\rangle\,dt,\qquad \operatorname{Im}w<0 .
$$
At $w=x-iy$ its boundary is the real-time word tested against $Y$ with slot $j$ shifted in time by $xv_j$. The error is at most $C(x)\sqrt y$ locally uniformly, with $C$ continuous, by step 3. That boundary is zero. Extend $P_{Y,F}^4$ by zero across a real interval. It is complex differentiable at each point of the interval with derivative zero, since $|P_{Y,F}(x-iy)|^4=O(y^2)$ locally uniformly. Holomorphic uniqueness gives $P_{Y,F}=0$ in the half-plane. This elementary edge argument is [SignalLaw.Law.zero](FromAxioms/SignalLaw.lean).

At fixed $w=-i$, multiply each $F_j$ by a normalized time bump around an arbitrary $t_j$. The supports shrink to $t$, so continuity and the unit product mass recover $\langle Y,\Psi(t-iv,q_tF)\rangle=0$. Any fixed tuple of profiles can be represented at these times by translating its representatives. With profiles held fixed, a horizontal section determines a holomorphic function in the tube. For instance, vary the imaginary depths from $v$ to any desired ordered depths along a complex line through the horizontal section. The intersection with the tube is convex, and real parameter values on the line give zeros. Thus $Y$ is orthogonal to every tube vector. This proves equality by taking orthogonal complements. The same uniqueness argument starting on the imaginary slice shows that positive strictly ordered Euclidean vectors generate $\mathcal K$. See [TimeDensity](FromAxioms/TimeDensity.lean).

To compare with the ordered Euclidean completion, disintegrate a positive packet vector into products of sharp sources. The vector-valued integrand is continuous for nonnegative times, including coincidences, by the row estimates and Cauchy–Schwarz for products. Set it equal to zero outside the nonnegative orthant. It is integrable since the packet has bounded time support. The Bochner integral identity follows from the scalar identity in step 1 by taking inner products against source vectors, and then against the difference of the two sides. Outside a null set the times are positive and distinct. Sorting them and using commutativity of the source algebra shows that the integrand lies in $\mathcal K$ almost everywhere. Thus packet vectors, and then the ordered Euclidean test vectors obtained by approximation, lie in $\mathcal K$. See [TimePackets](FromAxioms/TimePackets.lean) and [TimeOrdering](FromAxioms/TimeOrdering.lean).

Conversely take a strict positive time configuration and compact representative tests. For sufficiently narrow time bumps their tensor is supported on positive, ordered points. Its Euclidean vector is the corresponding packet vector. The weak limit is the prescribed sharp vector, by the unit mass and continuity at the chosen configuration. A closed subspace is weakly closed, and spatial truncation removes compactness. This proves the reverse inclusion. The isometries with equal range therefore give a unitary $J$ from $\mathcal H$ onto the ordered Euclidean space. It takes the vacuum to the vacuum. It intertwines time translations because both act by restriction of $U(t)$, hence also identifies the full generator graphs.

The spatial Euclidean flow translates every slot of an ordered packet simultaneously. Time bumps commute with this translation. Pass to sharp vectors as above and use imaginary-slice uniqueness to get the same matrix coefficient identity throughout the tube. Integration and the real boundary now identify the two spatial flows. Thus the earlier [spatial clustering](FromAxioms/SchwingerMixing.lean) holds on $\mathcal H$ for arbitrary matrix coefficients at either end of the spatial line, at fixed time difference. See [TimeResolved](FromAxioms/TimeResolved.lean), [TimeIdentification](FromAxioms/TimeIdentification.lean) and [TimeClustering](FromAxioms/TimeClustering.lean).

## 8. Spectrum and gap

For an observer $u_a=(\cosh a,\sinh a)$ write $H_a$ for the self-adjoint generator of $s\mapsto U(su_a)$ in the physical representation. Boost conjugacy carries its graph to that of the time generator. By the intertwining isometry and the transfer estimate,
$$
 \operatorname{Re}\langle x,H_a x\rangle\ge
 \tfrac1{16}\|x-\langle\Omega,x\rangle\Omega\|^2
 \qquad (x\in\operatorname{Dom}H_a).
$$
The vacuum is fixed, and this inequality makes the kernel exactly its span. The orthogonal complement reduces the generator. The self-adjoint resolvent estimate there excludes all real energies below $1/16$, while the vacuum summand has only energy zero. In particular the only translation-invariant vectors are scalar multiples of $\Omega$.

The joint translation representation gives a finite positive measure $\mu_x$ for each $x$ with mass $\|x\|^2$ and
$$
 \langle x,U(t,s)x\rangle=\int e^{-i(tp_0-sp_1)}\,d\mu_x(p).
$$
[PlaneMomentum](FromAxioms/PlaneMomentum.lean) uses the existing four-coordinate spectral construction by giving two extra translation directions the trivial action and projecting the measure onto the first two coordinates. The support test is important here. For a real linear frequency $L$ and a real resolvent point $b$ of the corresponding generator $H_L$, boundedness of the inverse gives $\|w\|\le C\|(H_L-b)w\|$ on its domain. In the bounded Cayley parametrization, write $w=r v$, $H_Lw=Bv$. Then the positive operator inequality
$$
 r^*r\le C^2 (B-br)^*(B-br)
$$
gives the same inequality for their scalar symbols almost everywhere. The denominator symbol $r$ is nonzero almost everywhere and $B/r=L$ there. Hence $1\le C|L-b|$ almost everywhere and, by closedness, on the support. A support point cannot have $L=b$. This proves [AxisSpectrum.reading](FromAxioms/AxisSpectrum.lean). The argument is on the support for each $L$, so one may quantify over all observers without intersecting uncountably many sets of full measure.

Consequently at each such point every reading $\cosh(a)p_0-\sinh(a)p_1$ is zero or at least $1/16$. Their nonnegativity implies $p_0\ge |p_1|$ by taking boosts in both directions. A nonzero null point can have arbitrarily small positive readings. A strictly timelike point has a rest frame with reading $\sqrt{p_0^2-p_1^2}$. Therefore
$$
 \operatorname{supp}\mu_x\ \subset\
 \{0\}\ \cup\ \{p:p_0\ge0,\ p_0^2-p_1^2\ge(1/16)^2\}.
$$
The right side is closed, so it also contains the support after projection. This proves a gap in invariant mass. It leaves open whether the bottom of the nonzero spectrum is an isolated particle mass. See [TimeGenerators](FromAxioms/TimeGenerators.lean), [TimeSpectrum](FromAxioms/TimeSpectrum.lean) and [PlaneMass](FromAxioms/PlaneMass.lean).

## 9. The connected four-point function

Symmetry of the lattice state gives $S(\Phi(f))=0$. Approximation in step 1 gives the same conclusion for the sharp field at nonnegative time. Imaginary-slice uniqueness and the real boundary give $W_1=0$.

Suppose, for contradiction, that the connected real-time fourth moment vanishes on all four-tuples. For $i<j$ put $d_{ij}=v_j-v_i>0$. Use $P_F=P_{\Omega,F}$ from step 7 at the appropriate degree. Form the holomorphic function
$$
 C_F(w)=P_F(w)-
 \sum_{(ij)(kl)}
 P_{(F_i,F_j)}(d_{ij}w)\,
 P_{(F_k,F_l)}(d_{kl}w),
$$
where the sum runs over $01|23$, $02|13$, $03|12$, and every pair is in its original order. At real parameter $x$ the four slots have time translations $xv_i$. The two translations in a pair differ by $d_{ij}x$. The two-slot velocity used to define $P$ has difference one, so a common translation aligns the translated pair exactly. By the assumed factorization the boundary is zero everywhere. Products and differences preserve the locally uniform $O(\sqrt y)$ error, since the boundary functions are continuous. The fourth-power extension argument therefore gives $C_F=0$ in the lower half-plane. See [SignalEdge](FromAxioms/SignalEdge.lean) and [SignalPairs](FromAxioms/SignalPairs.lean).

At any fixed $w=-iy$, localize each test by a normalized time bump. The limit is the **sharp** four-point function at $z=t-iyv$ minus its three pair products. A common complex shift aligns each two-slot configuration with the corresponding two entries of $z$, just as for the real translations. This limit uses ordinary continuity at positive depth. It requires no uniform estimate on the boundary values of shrinking bumps. Horizontal uniqueness now gives sharp Wick factorization throughout the tube, in particular at every strict positive Euclidean time configuration. See [SignalLimit](FromAxioms/SignalLimit.lean) and [SignalTube](FromAxioms/SignalTube.lean).

Choose the four compact probes with strictly ordered supports and strictly negative Euclidean cumulant from [SchwingerBoxes](FromAxioms/SchwingerBoxes.lean). Translate them together far enough in time to make all supports positive. In a commutative state the connected fourth moment of $a,b,c,d$ is
$$
 S\big(a[bcd-S(cd)b-S(bd)c-S(bc)d]\big).
$$
Use the one-slot disintegration of step 1 and cycle the slots four times. Whenever all four sections are present, the strict ordering holds. The resulting sharp integrand is zero by factorization. This contradicts the strict negative cumulant, which is unchanged by the common translation. Thus the real-time connected moment is nonzero on some tuple. Continuity and compact truncation give such a tuple of compact real tests. Its last field creates a nonzero vector orthogonal to the vacuum, since otherwise every term in the connected moment would vanish. See [SignalOrdinary](FromAxioms/SignalOrdinary.lean), [SignalWitness](FromAxioms/SignalWitness.lean) and [TimeExcitation](FromAxioms/TimeExcitation.lean).

## 10. The common cutoff limit and the earlier window boundary

First take tests with compact time support. Disintegrate the Euclidean product as in step 1. Joint continuity of state pairings, compact time support and integration one slot at a time give absolute integrability and equality with the multiple integral. For ordered positive supports the integrand is $M(-is,q_sF)$ inside the ordered chamber and vanishes outside. See [TimeDisintegration](FromAxioms/TimeDisintegration.lean) and [TimeEuclidean](FromAxioms/TimeEuclidean.lean).

For an arbitrary tuple $F$ of $k$ Schwartz tests, let $\sigma$ sort the coordinates of $s$ in increasing order and put $c=1+\|s\|_\infty$. Wherever the times are distinct the Euclidean integrand is
$$
  M\left(\big(-i(s_{\sigma(j)}+c)\big)_j,\quad
            \big((q_sF)_{\sigma(j)}\big)_j\right).
$$
Indeed, the translated times are strictly positive, so the sharp Euclidean identity applies. A common translation leaves the state pairing unchanged, and the Euclidean fields commute. The excluded hyperplanes have measure zero.

To justify integration even for overlapping tests with unbounded time support, take a product of fields with unit spatial profiles. Cauchy–Schwarz separates one factor at a time. At each step the exponents double, and the uniform one-row moment bounds of step 1 control the resulting moments independently of all the times. Restoring the profile norms bounds the absolute value by
$$
 C_k\prod_j\|(q_sF)_j\|\le
 C_k(1+\|s\|_\infty)^{-k-1}\prod_j p_{k+1}(F_j),
$$
where $p_d$ controls the spatial weight times $(1+|s_j|)^d$. This is integrable in $s$ and uniform along a sequence of compact truncations converging in Schwartz space. At distinct times the analytic moment is continuous in the profiles. Dominated convergence and continuity of the ordinary Euclidean moment now give the same integral formula for every $F$. See [TimeFullBound](FromAxioms/TimeFullBound.lean) and [TimeAllEuclidean](FromAxioms/TimeAllEuclidean.lean).

The full sequence of interacting lattice moments converges to this integral for every admissible exhaustion, including after a common orthogonal change of the test coordinates, by the earlier cutoff removal theorem. The real boundary of the same $M$ is the operator product moment on arbitrary spacetime tests by steps 3 and 4.

For the more precise comparison, take four ordered compact time windows, spatial displacements $x_j$, and spatially translated tests $G_j$. Write $C(z,g)$ for the analytic fourth cumulant formed from $M$ and its ordered two-slot restrictions. If $Q$ is the product of the four time intervals, choose $c$ so the first interval translated by $c$ starts at 1. Define
$$
 \mathcal W_x(w)=\int_Q C\left(
 \left(-i(s_j+c)+\sum_{l<j}w_l\right)_{0\le j<4},\ q_s G\right)\,ds,
 \qquad \operatorname{Im}w_l<0 .
$$
All configurations lie inside the tube, including those over the faces of $Q$. Compactness and joint continuity give local bounds uniform in $s$. The integral is holomorphic on each complex line by the Cauchy estimate with a local majorant. At $w=-iu$, $u_l>0$, it is precisely the connected Euclidean moment for the probes displaced in time by $\sum_{l<j}u_l$. Indeed, disintegrate the shifted tests and undo their time translations in the integration variables. The additional common translation by $c$ drops out.

Fix two coordinates and apply one-variable uniqueness in the third, first with the other coordinates on their imaginary axes. Repeat until all coordinates are free. Thus $\mathcal W_x$ equals the previous [slab continuation](FromAxioms/SchwingerMultitime.lean) on the full product of three lower half-planes. Its growth and joint tested boundary follow immediately. In particular the earlier nonvanishing result for the window boundary holds for this smearing of the local analytic cumulant. See [SignalIntegration](FromAxioms/SignalIntegration.lean), [SignalWindow](FromAxioms/SignalWindow.lean), [SignalCompatibility](FromAxioms/SignalCompatibility.lean) and [SignalBoundary](FromAxioms/SignalBoundary.lean).

The coupling was arbitrary in the original common interval. All auxiliary clipping, time localization and truncation parameters have been removed. The Hilbert space, vacuum, translation measures, field operators and connected moments above come from that one limiting state.
