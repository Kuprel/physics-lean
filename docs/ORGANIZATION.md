# Where proofs belong

Use `lean/math/` only for pure mathematics proved with at most Lean’s three
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).
The statement, definitions, and proof must be free of physical assumptions
and physical constants, including indirect dependencies.

Everything else belongs in `lean/physics/`.

Keep general definitions and theorems in `lean/math/`. Put named, fixed
numerical values in `lean/physics/`, including coefficients, example values
and bounds defined by a formula. Move declarations that depend on them
there too. A mixed module can keep its general part in math and import
that part from its physics counterpart. Ordinary numerals in a formula,
local proof steps and functions of parameters can stay in math.

Definitions that describe a physical system belong in `lean/physics/` too: sites,
Hamiltonians, gaps, ground states and the entropy of a region. So do checks that build on
the definitions of another project. Keep their general lemmas in `lean/math/`. That folder
has no nested folders, because `checks/AuditMath.lean` reads only the files that
`math/All.lean` lists.

Two files in `lean/math/` prove nothing. `AxiomScan.lean` is a tool for the audits in
`lean/checks/`, and checks of pure mathematics may not import physics.
`Irreducible.lean` stops Lean from unfolding the real numbers and other basic
definitions while it searches for a proof. A file that imports Mathlib directly
should import it too.

The result registry keeps existing IDs when declarations move. Look up
the current file in `lean/results.tsv`. Open questions with fixed values
live in `lean/physics/UnsolvedTargets.lean`. The two layers share the
`UnsolvedTargets` namespace.
