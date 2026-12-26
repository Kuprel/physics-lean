import math.EuclideanWordSU2Links

/-!
# Checks for Wilson's SU(2) theory

The examples compute a moment of the invariant measure on SU(2), evaluate Wilson's weight
against the trivial character, restate the gauge invariance of the trace of the holonomy and
the dictionary for particular numbers of links, and apply the continuum limit with the
physical scaling `L ∝ n ∝ 1/a`, `β ∝ 1/a²`. The axiom reports cover the main steps.
-/

open Theory.EuclideanWord Theory.EuclideanWord.SU2Haar Theory.EuclideanWord.SU2Links
open MeasureTheory Filter Topology
open scoped Quaternion

/-- Under the invariant measure the real part of a unit quaternion has mean square `1/4`, as for
the uniform measure on the 3-sphere: this is the orthonormality of the spin-1/2 character. -/
example : ∫ x, (x : ℍ).re ^ 2 ∂haarS = 1 / 4 := by
  have h := char_orth 1 1
  rw [ite_eq_left rfl] at h
  have e : ∀ x : SU2, cheb 1 (x : ℍ).re * cheb 1 (x : ℍ).re = 4 * (x : ℍ).re ^ 2 := fun x => by
    rw [cheb_one]
    ring
  simp_rw [e] at h
  rw [integral_const_mul] at h
  linarith

/-- Wilson's plaquette weight against the trivial character is `c β 1/(π β)` whatever the
other link variable. -/
example (β : ℝ) (hβ : 0 < β) (X : SU2) : ∫ x, wt β (X * x⁻¹) ∂haarS = lam β 0 := by
  have h := weight_char hβ 0 X
  simp only [cheb_zero, mul_one] at h
  exact h

/-- The holonomy of three links is conjugated by a gauge transformation, so its trace is gauge
invariant. -/
example (v y : Fin 3 → SU2) :
    ((hol (Theory.WilsonTransfer.gauge id (tgt 3) v y) : SU2) : ℍ).re = ((hol y : SU2) : ℍ).re :=
  hol_re_gauge v y

/-- Half the trace in the defining representation is the real part of the quaternion. -/
example (x : SU2) : su2Colour.trace x = (x : ℍ).re := trace_eq x

/-- Wilson's SU(2) theory on three links has the tables of the SU(2) flux model with factors
`s ^ 3`, for any law of the temporal gauge transformations. -/
example (ν : Measure (Fin 3 → SU2)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (β : ℝ)
    (hβ : 0 < β) (w : List (Symbol ℝ)) : (lattice 3 ν hβ).table w = (Flux.su2 β hβ 3).table w :=
  tables_agree 3 ν hβ (by norm_num) w

/-- Four links and three transfer steps per letter give the flux factors `s ^ 12`. -/
example (β : ℝ) (hβ : 0 < β) (w : List (Symbol ℝ)) :
    (lattice 4 (links 4) hβ).table (Abelian.spread 3 w) = (Flux.su2 β hβ 12).table w :=
  lattice_spread 4 hβ (links 4) (by norm_num) (by norm_num) w

/-- The physical scaling: `L = n = k + 1` and `β = (k + 1)²`, so `L n/β = 1`. Two Wilson loops
obey the SU(2) area law with `τ = 1`. -/
example (x y : ℝ) :
    Tendsto (fun k : ℕ => (lattice (k + 1) (links (k + 1))
      (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)).table
      (Abelian.spread (k + 1) [some y, some x])) atTop
      (𝓝 ((1/4 + Real.exp (-3) * Real.cos x * Real.cos y / 16 : ℝ) : ℂ)) := by
  have hβ : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hLn : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 2)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr (fun k => ?_)
    push_cast
    rw [eq_div_iff (by positivity)]
    ring
  have h := lattice_area (β := fun k : ℕ => ((k : ℝ) + 1) ^ 2) (L := fun k => k + 1)
    (n := fun k => k + 1) (fun k => by positivity) (fun k => Nat.succ_pos k)
    (fun k => Nat.le_add_left 1 k) zero_le_one hβ hLn x y
  rwa [mul_one] at h

#print axioms SU2Haar.haarS_map
#print axioms SU2Haar.integral_rot
#print axioms SU2Haar.disk
#print axioms SU2Haar.disk_slices
#print axioms SU2Haar.cos_subst
#print axioms SU2Haar.odd_part
#print axioms SU2Haar.torus_char
#print axioms SU2Haar.weight_char
#print axioms SU2Haar.char_orth
#print axioms SU2Haar.lam_ratio
#print axioms SU2Links.tele
#print axioms SU2Links.hol_gauge
#print axioms SU2Links.hol_re_gauge
#print axioms SU2Links.repM_mul
#print axioms SU2Links.trace_eq
#print axioms SU2Links.kernel_prod
#print axioms SU2Links.links_succ
#print axioms SU2Links.one_link
#print axioms SU2Links.chain
#print axioms SU2Links.hol_integral
#print axioms SU2Links.gauge_integral
#print axioms SU2Links.free_mode
#print axioms SU2Links.transfer_mode
#print axioms SU2Links.wloop_mode_zero
#print axioms SU2Links.wloop_mode_succ
#print axioms SU2Links.ground_const
#print axioms SU2Links.mode_orthonormal
#print axioms SU2Links.T_mode
#print axioms SU2Links.U_vac
#print axioms SU2Links.U_T
#print axioms SU2Links.U_A
#print axioms SU2Links.tables_agree
#print axioms SU2Links.lattice_spread
#print axioms SU2Links.lattice_tendsto
#print axioms SU2Links.lattice_area
