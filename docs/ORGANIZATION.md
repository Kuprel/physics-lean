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

The result registry keeps existing IDs when declarations move. Look up
the current file in `lean/results.tsv`. Open questions with fixed values
live in `lean/physics/UnsolvedTargets.lean`. The two layers share the
`UnsolvedTargets` namespace.
