import math.EuclideanWordLinks

/-!
# Checks for Wilson's abelian theory on a circle of links

The examples restate the dictionary for particular numbers of links, show why at least one
link is needed, and apply the continuum limit with the physical scaling `L ∝ n ∝ 1/a`,
`β ∝ 1/a²`. The axiom reports cover the main steps.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Flux Theory.EuclideanWord.Links
open MeasureTheory Filter Topology

/-- With no links the holonomy is trivial and every mode is the constant function, so the modes
are orthonormal only with at least one link. -/
example (m : ℤ) : mode 0 m = 1 := by
  ext y
  simp [mode_apply, hol]

/-- The holonomy of three links is gauge invariant. -/
example (v y : Fin 3 → Circle) : hol 3 (Theory.WilsonTransfer.gauge id (tgt 3) v y) = hol 3 y :=
  hol_gauge 3 v y

/-- Wilson's theory on five links has the tables of the flux model with factors `r ^ 5`, for
any law of the temporal gauge transformations. -/
example (ν : Measure (Fin 5 → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (β : ℝ)
    (hb : 0 ≤ β) (w : List (Symbol ℝ)) : (lattice 5 ν hb).table w = (u1 β hb 5).table w :=
  tables_agree 5 ν hb (by norm_num) w

/-- Four links and three transfer steps per letter give the flux factors `r ^ 12`. -/
example (β : ℝ) (hb : 0 ≤ β) (w : List (Symbol ℝ)) :
    (lattice 4 (links 4) hb).table (Abelian.spread 3 w) = (u1 β hb 12).table w :=
  lattice_spread 4 hb (links 4) (by norm_num) (by norm_num) w

/-- The physical scaling: `L = n = k + 1` and `β = (k + 1)²`, so `L n/β = 1`. Two Wilson loops
obey the area law with `τ = 1`. -/
example (x y : ℝ) :
    Tendsto (fun k : ℕ => (lattice (k + 1) (links (k + 1)) (sq_nonneg ((k : ℝ) + 1))).table
      (Abelian.spread (k + 1) [some y, some x])) atTop
      (𝓝 ((1/4 + Real.exp (-1) * Real.cos (x - y) / 8 : ℝ) : ℂ)) := by
  have hβ : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hLn : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 2)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr (fun k => ?_)
    push_cast
    rw [eq_div_iff (by positivity)]
    ring
  exact lattice_area (β := fun k : ℕ => ((k : ℝ) + 1) ^ 2) (L := fun k => k + 1)
    (n := fun k => k + 1) (fun k => sq_nonneg ((k : ℝ) + 1)) (fun k => Nat.succ_pos k)
    (fun k => Nat.le_add_left 1 k) zero_le_one hβ hLn x y

#print axioms hol_gauge
#print axioms kernel_prod
#print axioms site
#print axioms free_mode
#print axioms transfer_mode
#print axioms wloop_mode
#print axioms ground_eq
#print axioms ground_const
#print axioms mode_orthonormal
#print axioms holU_single
#print axioms T_mode
#print axioms A_mode
#print axioms U_vac
#print axioms U_T
#print axioms U_A
#print axioms iso_responses
#print axioms tables_agree
#print axioms lattice_spread
#print axioms lattice_tendsto
#print axioms lattice_area
