# Counting the full Coulomb eigenspace by moments

Brett Kuprel

This note addresses the full-space multiplicity assertion in [hydrogen-spectrum](../todo.txt) and the adjoining question about the essential spectrum and positive atoms. The existing [Hydrogen.lean](FromAxioms/Hydrogen.lean) counts regular separated solutions. The additional step is to bound the dimension for arbitrary eigenfunctions without assuming that they separate.

## Statement

Work in units $\hbar=1$. Let $m,\gamma>0$, $r=|x|$, and let $H$ be the operator associated with the form

$$
q[u]=\frac1{2m}\int_{\mathbb R^3}|\nabla u|^2\,dx
       -\gamma\int_{\mathbb R^3}\frac{|u|^2}{r}\,dx,\qquad D(q)=H^1(\mathbb R^3).
$$

The form is closed and bounded below. Its operator is self-adjoint. The essential spectrum is $[0,\infty)$ and there are no nonnegative eigenvalues. The negative spectrum consists of

$$
E_n=-\frac{m\gamma^2}{2n^2},\qquad n=1,2,\ldots .
$$

For each $n$ the eigenspace is precisely the image in $L^2$ of the regular span in `Hydrogen.span_regular` and has complex dimension $n^2$ before spin.

## The operator

Hardy's inequality in three dimensions gives $\|u/r\|_2\le 2\|\nabla u\|_2$. For a smooth compactly supported function, expand the nonnegative integral of $|\nabla u+xu/(2r^2)|^2$ and use $\operatorname{div}(x/r^2)=1/r^2$. The inner boundary term is $O(\epsilon)$ on the sphere of radius $\epsilon$. Density gives the inequality on $H^1$. Consequently

$$
\gamma\int |u|^2/r\le 2\gamma\|u\|_2\|\nabla u\|_2
\le \varepsilon\|\nabla u\|_2^2+\gamma^2\varepsilon^{-1}\|u\|_2^2.
$$

For $\varepsilon<1/(2m)$ a positive shift of this form defines an equivalent $H^1$ norm. The first representation theorem for closed semibounded forms gives $H$. In its weak equation, $\gamma u/r$ belongs to $L^2$ by Hardy, so $\Delta u\in L^2$. Fourier transformation gives $u\in H^2$. Conversely every $H^2$ function belongs to the operator domain by integration by parts. Thus $D(H)=H^2(\mathbb R^3)$.

The potential restricted to $r\le R$ belongs to $L^2(\mathbb R^3)$ and the remaining part has uniform bound $\gamma/R$. Multiplying the free resolvent by the truncated potential gives a Hilbert–Schmidt operator, since the resolvent multiplier $(|p|^2/(2m)+1)^{-1}$ is square integrable. The norm limit is compact. Weyl's theorem gives $\sigma_{\rm ess}(H)=[0,\infty)$ and all negative spectral points are discrete eigenvalues. See also [Teschl, Mathematical Methods in Quantum Mechanics, Chapter 10, Theorem 10.2](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=234).

## A recurrence valid for every negative-energy eigenfunction

Suppose $Hu=Eu$ with $E=-\kappa^2/(2m)$ and $\kappa>0$. For nonnegative integers $a,b,c,j$ write $P=x_1^a x_2^b x_3^c$, $d=a+b+c$, and $k=d+j$. Define the complex-linear moments

$$
M(P,j)=\int_{\mathbb R^3}u(x)e^{-\kappa r}r^{j-1}P(x)\,dx .
$$

All exist by Cauchy–Schwarz, since even the singular factor $1/r$ is locally square integrable. The real test $v=e^{-\kappa r}r^jP$ belongs to $H^2$. Near the origin it and its first derivatives are bounded and its second derivatives are $O(1+1/r)$. Integration by parts outside a shrinking ball shows that these are also the weak derivatives, since both boundary terms tend to zero. At infinity the exponential controls all polynomial factors.

Using $x\cdot\nabla P=dP$ and the product rule off the origin gives

$$
2m(H-E)v=e^{-\kappa r}\left(
2[\kappa(k+1)-m\gamma]r^{j-1}P
-j(2d+j+1)r^{j-2}P-r^j\Delta P
\right).
$$

Test the eigenvalue equation with $v$ and use self-adjointness. The result is

$$
2[\kappa(k+1)-m\gamma]M(P,j)
= j(2d+j+1)M(P,j-1)+M(\Delta P,j+1). \tag{1}
$$

A term with zero coefficient is omitted, and the moment is extended linearly to polynomials. Every nonzero term on the right has total degree $k-1$.

## Why the moments determine the state

Let $g=u e^{-\kappa r}/r$. For any $0<\eta<\kappa$, $e^{\eta r}g\in L^1$ by Cauchy–Schwarz. If all the $j=0$ moments vanish, every Cartesian polynomial moment of $g$ is zero. For any real unit vector $\xi$ the function

$$
F_\xi(z)=\int g(x)e^{-iz\,\xi\cdot x}\,dx
$$

is holomorphic in $|\operatorname{Im}z|<\kappa$. Differentiation under the integral is justified on smaller strips by the same exponential bound. Every derivative at zero vanishes. The identity theorem gives $F_\xi=0$ on the strip for every direction. Uniqueness of the Fourier transform on $L^1$ implies $g=0$ almost everywhere, hence $u=0$.

## Counting the free data

If $m\gamma/\kappa$ is not a positive integer, induction in (1) makes all the moments zero. Thus $E$ cannot be an eigenvalue. Otherwise write $m\gamma/\kappa=n$. All moments below degree $n-1$ vanish, and all those above it follow recursively from that degree.

At degree $n-1$ one has the additional identity

$$
M(P,j+2)=\sum_{i=1}^3 M(x_i^2P,j)
$$

because $r^2=x_1^2+x_2^2+x_3^2$. It reduces the independent data to $j=0,1$. Fix $c=n-1-i$ for $0\le i<n$. Then $a+b+j=i$ leaves $i+1$ choices at $j=0$ and $i$ choices at $j=1$. Hence the moment map takes values in a space of dimension

$$
\sum_{i=0}^{n-1}(2i+1)=n^2.
$$

If this vector is zero, the identity first kills all degree-$n-1$ moments and then (1) kills every higher degree. The uniqueness argument proves injectivity. This is an upper bound for the entire $L^2$ eigenspace.

## Attainment and equality of the spaces

For $0\le\ell<n$ let $P_\ell$ be any homogeneous harmonic polynomial of degree $\ell$ and put $J=n-\ell-1$. At $\kappa=m\gamma/n$ take $p(r)=\sum_{j=0}^J b_j r^j$ with $b_0=1$ and

$$
b_{j+1}=\frac{2\kappa(j-J)}{(j+1)(2\ell+j+2)}b_j\qquad(0\le j<J).
$$

The displayed differential identity before (1) gives $(H-E_n)e^{-\kappa r}p(r)P_\ell=0$ by matching adjacent powers. These functions belong to $H^2$ by the same test-function estimate. They are the regular radial solutions of [HydrogenRadial.lean](FromAxioms/HydrogenRadial.lean), unique up to scalar at fixed $\ell$ and energy by `proportional`. Taking a harmonic basis at each $\ell$ gives precisely the separated span described by `Hydrogen.span_regular`. The basis functions are continuous, so a linear combination zero almost everywhere is zero everywhere. The independence proved in `Hydrogen.independent` survives the passage to $L^2$. Thus the span already has dimension $n^2$ inside the full eigenspace. The upper bound proves equality.

## The continuum has no bound-state atoms

Write $q=T-\gamma V$ in sesquilinear form, with $T$ the kinetic form and $V$ the positive $1/r$ form. Let $U_su(x)=s^{3/2}u(sx)$ for $s>0$. This map is unitary on $L^2$ and strongly continuous on $H^1$ at $s=1$, first on smooth compactly supported functions by dominated convergence and then by density and the local uniform bound on its norm. For any eigenvector, both $q(U_su,u)$ and $q(u,U_{1/s}u)$ equal $E\langle U_su,u\rangle$. A change of variables therefore yields

$$
(s^2-1)T(u,U_{1/s}u)=\gamma(s-1)V(u,U_{1/s}u).
$$

Divide by $s-1$ and take $s\to1$. Then $2T(u,u)=\gamma V(u,u)$, so $E\|u\|_2^2=-\gamma V(u,u)/2<0$ for every nonzero eigenvector. Spectral projections onto singletons are the projections onto eigenspaces. Every radial channel is reducing by rotation invariance and the spherical harmonic decomposition. Its spectral measures therefore have no atoms at positive energies. This argument makes no claim about singular continuous spectrum.

## Scope of the Lean check

[FromAxioms/CoulombMoments.lean](FromAxioms/CoulombMoments.lean) proves that the continuous separated shell stays linearly independent in the actual complex space $L^2(\mathbb R^3)$, with span of dimension $n^2$. The file also proves the recurrence induction, the injection into the $n^2$ entries, the resonance criterion and the equality of spaces **given** the moment identities, the separation of states by their moments and inclusion of the shell. The functional-analytic construction of the operator, those inputs for the Coulomb form and the continuum argument above are written proofs. They have not been formalized here.

Run `lake build FromAxioms.CoulombMoments` followed by `lake env lean CheckCoulombMoments.lean` in the Lean project. The latter file audits seven declarations.
