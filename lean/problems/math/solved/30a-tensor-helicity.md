# Two tensor polarizations at each nonzero momentum

[`adapted`](../../../math/TensorHelicity.lean) moves the spatial
momentum to the third axis by a linear isometry. In this frame
[the transverse traceless equations](../../../math/WavePolarizations.lean)
give a bijection between the real polarizations and the two entries
$a=h_{11}$ and $b=h_{12}$. The transverse block is
$$\begin{pmatrix} a & b \\ b & -a \end{pmatrix}.$$
Its squared norm is $2(a^2+b^2)$.

Conjugating this block by an axial rotation through $\theta$ rotates
$(a,b)$ through $2\theta$. `independent` shows that $a+i b$ and $a-i b$
are independent coordinates after complexification. `spin_two` computes
their phases $e^{\pm 2i\theta}$ directly. The time component of the
wave covector is arbitrary here. This permits a modified dispersion
relation without assuming the massless wave equation.
