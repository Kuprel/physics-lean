# One emission or several?

A state can lose four units of charge in one step or two steps of
size two. Do their amplitudes have the same sign? Can the ratio tell
us how much charge we started with?

**In the far field, the signs are opposite.** For any fixed rank,
the ratio is independent of the incoming charge wherever it is
defined. At [finite height](FiniteHeight.md) that independence fails.
These are oscillator and reduced droplet calculations.

## The two far-field calculations

Let $w=[q_1,\ldots,q_d]$ be a list in emission order. Write
$Q=\sum_i q_i$ and take $q_i\ge2$ and $Q\le k\le N$.
The two endpoint states and each light probe have their own norm.
There is no measurement of an intermediate column.

* **Vacancy.** The [occupied levels](Vacancy.md) omit one orbital.
  A field of order $q$ moves the vacancy by $q$ and contributes a
  signed factor $h_q$ divided by the vacuum unit $\sqrt{C_q}$.
  [Iterating this operation](../lean/math/DropletVacancyWords.lean)
  leaves just the ratio of endpoint norms.
* **Matrix.** Work directly with matrix entries. Pair a product of
  centered traces times the smaller centered minor with the incoming
  centered minor. [Exchanging rows](../lean/math/MinorExchange.lean)
  negates a product under these tests. In the [quotient by polynomials
  invisible to all the minor tests](../lean/math/MinorAnnihilator.lean),
  this gives $X^2=-\operatorname{tr}(X)X$. Centering and contracting
  the trace then [lowers a column](../lean/math/MinorContraction.lean).
  [The matrix norm](../lean/math/MinorNorm.lean) and
  [repeated insertions](../lean/math/MinorWords.lean) follow in the
  matrix variables. The quotient identity applies inside the pairing.
  A general matrix need not satisfy it.

The [comparison](../lean/math/D3VacancyWords.lean) uses the existing
calculation of the light-state norms to identify the units on both
sides. It proves, with the norms $H_k$ of the [vacancy model](Vacancy.md),

$$
A(k,w)=
\sqrt{H_{k-Q}/H_k}
\prod_{q\in w}\frac{(N+1)(-1/N)^q-(-1-1/N)^q}{\sqrt{C_q}}.
$$

A missing endpoint at $k-Q=1$ gives zero by convention. The vacuum at
$k-Q=0$ is present. The factors separate the incoming charge from the
path for fixed $Q$. Therefore changing charge does not reveal a new
relative phase or magnitude in this far-field test.

## A sign that matters

For $4\le k\le N$ the [signed relation](../lean/math/D3VacancyCancel.lean)
is $A(k,[2,2])=-r_N A(k,[4])$, where $0<r_N<1$ and

$$
r_N^2=\frac{(N+1)(N^4-6N^2+18)}{(N-1)(N^2+3N+3)^2}.
$$

At $N=k=4$ the direct power is $961/3649$, the split power is
$10/123$ and their ratio is $890/2883$. The
[vacancy test](../lean/checks/CheckVacancyPaths.lean) runs without
the matrix transition. The [matrix test](../lean/checks/CheckVacancyWords.lean)
checks the same numbers.

Adding the two amplitudes with equal coefficients before squaring
gives relative power $(1-r_N)^2$ compared with the direct path, as
long as the direct amplitude is nonzero. Multiplying this relative
power by $N^2$ gives a limit of 4. The paths nearly cancel. This
coherent addition is different from the [conditional probabilities
of two distinguishable outcomes](FiniteHeight.md#normalization).
