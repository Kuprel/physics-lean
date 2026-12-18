# Global AdS₃ and the two special linear actions

For `−u²−v²+x²+y² = −1`, the [coordinate matrix](../../../math/AdSHyperboloid.lean)

    [ u+x   y+v ]
    [ y−v   u−x ]

has determinant one. Its inverse change of coordinates is linear. The
resulting homeomorphism identifies the entire unit hyperboloid with
`SL(2,ℝ)`. The two-sided action preserves the ambient quadratic form and
its polarization, hence also the induced metric.

## Integration and kernel

[The action](../../../math/AdSAction.lean) is `(g,h)·X = gXh⁻¹`.
An element in the kernel fixes the identity, so `g = h`. It then fixes
every matrix exactly when `g` is central. A central matrix in `SL(2,ℝ)`
is scalar, and determinant one forces the scalar to be `1` or `−1`.

[Exponentiating traceless matrices](../../../math/AdSFlows.lean) gives
integral curves `exp(tM) X exp(−tN)` with derivative `MX−XN` for all
real time. The [ingoing patch](../../../math/AdSPatch.lean) uses
`r = exp(q)`, `a = t+x`, `b = t−x` and the matrix

    [ ra+1   rab+a+b ]
    [ r      rb+1    ].

Its image is precisely the open set with positive lower-left entry.
The metric is `−r² dt² + 2r dt dq + r² dx²`. [Evaluation of the fields](../../../math/AdSLocalFields.lean)
and [the integration theorem](../../../math/AdSIntegration.lean) match
all three velocity components in the [local classification](../../../math/AdSKilling.lean).
That classification uses the bracket-preserving inverse flow and the
right projective coordinate with its sign reversed. Conjugation by
`diag(1,−1)` implements the right basis change. The global curve remains
defined if it leaves the patch.

## Universal cover

[The first column](../../../math/AdSColumns.lean) is a nonzero complex
number `z`. The second column is the determinant-one perpendicular vector
plus a real multiple of the first. This gives a homeomorphism with
`ℂ* × ℝ`. [Unwrapping](../../../math/AdSProjection.lean) the first
coordinate via `exp` produces a covering by the simply connected space
`ℂ × ℝ`. [Lifting multiplication and inversion](../../../math/AdSCoverGroup.lean)
makes it a topological group. Uniqueness of pointed lifts proves the
group laws.

[The lifted action](../../../math/AdSUniversal.lean) projects to the
original action, including each one-parameter flow. Its kernel is the
diagonal copy of the centre. The centre is exactly the preimage of
`{I,−I}` because the two translations by any central lift agree at the
identity and lift the same map. Finally, [the winding calculation](../../../math/AdSCenter.lean)
identifies that centre with the integers. A kernel pair consists of
**the same** integer half-turn in both factors.
