# A necessary norm condition for magic-state codes

The [threshold question](https://openquantumproblems.com/p/A40) asks whether
a stabilizer protocol can distill T-type states past the five-qubit threshold.
An integer weight distribution can predict a better threshold even if no
code has those weights. We can rule out five concrete proposals that way.

## The condition

Let $C$ be a linear code of dimension $m$ over $\mathbb F_4$, of length
$n=2m+1$, with $\sum_i x_i^2 y_i=0$ for all $x,y\in C$. Taking $x=y$
shows that the weight of every word is even. Write $A_w$ for the number of
words of weight $w$, including the zero word. Define

$$
S=\sum_{j=0}^m (-1)^j 3^{m-j} A_{2j},\qquad
Q(a,b)=a^2-ab+b^2.
$$

The [norm theorem](../../math/SpectrumNorm.lean) proves the following alternatives.

| $m\bmod 3$ | Necessary value of $S$ for some integers $a,b$ |
|---|---|
| 0 | $Q(a,b)$ |
| 1 | $0$ |
| 2 | $2Q(a,b)$ |

## Five exclusions

For the proposed distributions in [Kalra and Prakash, Appendix B](https://arxiv.org/pdf/2501.10163v3#page=44),
the [checked coefficient lists and exclusions](MagicStateSpectra.lean) give the following tests.
The last column is the exponent of the indicated prime in the number
required to be a norm. In the last case of the theorem we test $2S$ since
$4Q(a,b)=Q(2a,2b)$.

| Equation | Length | $S$ | Norm required | Obstruction |
|---|---:|---:|---|---|
| B.2 | 23 | 15,925,248 | $2S$ | $v_2=17$ |
| B.3 | 29 | 1,358,954,496 | $2S$ | $v_2=25$ |
| B.6 | 25 | 106,168,320 | $S$ | $v_5=1$ |
| B.8 | 31 | 2,038,431,744 | $S$ | $v_2=23$ |
| B.10 | 31 | 60,133,736,448 | $S$ | $v_{59}=1$ |

For $p=2,5,59$, the polynomial $z^2-z+1$ has no root modulo $p$.
If $p$ divides $Q(a,b)$, then $p$ divides both $a$ and $b$, since
otherwise $a/b$ would be a root or $b=0$ modulo $p$ would force $a=0$
there too. Dividing both coordinates by $p$ removes a factor of $p^2$.
Thus none of the five odd exponents is possible.

This excludes these weight distributions, including the highlighted
23- and 29-input examples. It leaves other distributions at the same
lengths and the unrestricted stabilizer question open.

## Proof of the norm theorem

Use the [four-letter alphabet](../../math/FourLetters.lean) with $\alpha^2=\alpha+1$
over $\mathbb F_2$. In the Eisenstein integers let $\zeta^2+\zeta+1=0$ and
$\delta=1+2\zeta$, so $\delta^2=-3$. Define three functions on the letters.

* $f(0)=3$ and $f(x)=\delta$ for $x\ne0$.
* $\chi(0)=0$ and $\chi(\alpha^r)=\zeta^r$. Set $g=f\chi$.
* $\epsilon(a+b\alpha)=(-1)^a$ for $a,b\in\mathbb F_2$.

Write $[x,y]=f(x)g(y)-g(x)f(y)$ and

$$
H(x,u,y)=\epsilon(x^2u+(x+u)^2y+y^3)\, f(x+u+y).
$$

The [two local identities](../../math/PairKernel.lean) are finite calculations
in the Eisenstein integers. Lean checks them by reduction.

$$
\begin{aligned}
3H(x,0,y)&=f(x)\overline{f(y)}+2g(x)\overline{g(y)},\\
9\sum_{u\in\mathbb F_4}H(a,u,b)H(c,u,d)&=4[a,c]\overline{[b,d]}.
\end{aligned}
$$

Pair $2m$ coordinates arbitrarily and call the remaining coordinate $*$.
Let $D$ consist of words constant on each pair and zero at $*$. Write
$d=\dim(C\cap D)$. Sum $\prod_i H(x_i,u_i,y_i)$ over $x,y\in C$ and $u\in D$.

**First sum over the code.** For $u\in C$ every sign is positive after
multiplying over the coordinates. The sum over $x,y$ is then
$4^m\sum_{x\in C}\prod_i f(x_i)=4^m3^{m+1}S$.
For $u\notin C$, there is a $c\in C$ with $\sum_i u_i^2 c_i=\alpha$.
Indeed, $u$ is isotropic. If orthogonal to $C$, adjoining it would violate
the [dimension bound](../../math/HermitianDimension.lean). Scale a word with nonzero
pairing to obtain $c$. Simultaneously translating $x,y$ by $c$ preserves
$x+u+y$ and contributes the sign $\epsilon(\alpha+\alpha^2)=-1$.
This [cancels the entire sum](../../math/CodeContraction.lean) for that $u$.

**First sum over the pairs.** Put $B(x)=\prod_{(i,j)}[x_i,x_j]$ over the
chosen pairs, $V=\sum_{x\in C} f(x_*) B(x)$ and
$W=\sum_{x\in C} g(x_*) B(x)$. The two local identities and the preceding
calculation give the [exact identity](../../math/PairingNorm.lean)

$$
4^d 3^{3m+2} S=V\overline V+2W\overline W.
$$

Multiplication of all codewords by $\alpha$ permutes $C$ and gives
$V=\zeta^m V$ and $W=\zeta^{m+1} W$. At least one term vanishes.
When both vanish $S=0$. For the other two cases, the factors of four
can be removed by the argument at $p=2$ above. Factors of three can
also be removed. If $3$ divides $Q(a,b)$ then $a+b=3k$ and
$Q(a,b)=3Q(b-k,b-2k)$. In the case $V=0$ this first shows that $2S$
is a norm. Both coordinates are then even, giving $S=2Q(a,b)$ for
some integers $a,b$.
