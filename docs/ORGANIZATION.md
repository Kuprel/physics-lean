# Where proofs belong

Use `lean/math/` only for pure mathematics proved with at most Lean’s three
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).
The statement, definitions, and proof must be free of physical assumptions
and physical constants, including indirect dependencies.

Everything else belongs in `lean/physics/`.
