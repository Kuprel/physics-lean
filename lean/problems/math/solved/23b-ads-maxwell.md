# Maxwell balance on the Poincaré patch

Take L > 0. In coordinates (r,t,x), where r = −log z, the squared
length of the tangent (u,h,v) is

    L² (u² + exp(2r) (−h² + |v|²)).

[PoincareAdS.pullback](../../../math/AdSMaxwell.lean) obtains this
same value from the ambient embedding and by evaluating the smooth
[AdS tensor](../../../math/AntiDeSitter.lean). The metric is symmetric
and its inverse has reciprocal radial scale and opposite exponent.
The coordinate derivatives commute. The Levi-Civita connection is
torsion free and metric compatible.

Let F be any smooth antisymmetric tensor satisfying dF = 0 and
∇ᵃ Fₐᵦ = Jᵦ. In [the Maxwell convention](../../../math/Maxwell.lean)
the current has a lower index. The [balance theorem](../../../math/AdSMaxwell.lean)
specializes the two covariant identities to this metric and yields

    ∇ᵃ Jₐ = 0,       ∇ᵃ Tₐᵦ = J_c g^{ce} F_{be}.

Thus the vacuum field has divergence-free stress. For a potential A,
antisymmetry and closure of F = dA follow by commutation of the smooth
partial derivatives. No gauge or boundary data enter these local identities.
