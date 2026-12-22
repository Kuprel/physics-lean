import physics.EuclideanWordSU2Fermion

/-!
# Checks for the free fermion of the SU(2) theory

The examples evaluate the vacuum wave `√2 sin θ`, including its zeros where the two eigenvalues
of the holonomy meet. They check Weyl's formula for spin one, the energy of the first excited
state, the dictionary with the continuum SU(2) theory and the area law. They also check
convergence of Wilson's lattice theory to the fermion under the physical scaling. The axiom
reports cover the main steps.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Fermion Theory.EuclideanWord.SU2Links
open MeasureTheory Filter Topology
open scoped Real

/-- The vacuum wave is `√2` at `θ = π/2`. -/
example : sineFun 1 ((π / 2 : ℝ) : AddCircle (2 * π)) = (Real.sqrt 2 : ℂ) := by
  rw [sineFun_coe, Int.cast_one, one_mul, Real.sin_pi_div_two, mul_one]

/-- The vacuum wave vanishes where the eigenvalues `e^{±iθ}` coincide, at `θ = 0` and
`θ = π`. -/
example : sineFun 1 ((0 : ℝ) : AddCircle (2 * π)) = 0 ∧
    sineFun 1 ((π : ℝ) : AddCircle (2 * π)) = 0 := by
  constructor
  · rw [sineFun_coe, mul_zero, Real.sin_zero, mul_zero, Complex.ofReal_zero]
  · rw [sineFun_coe, Int.cast_one, one_mul, Real.sin_pi, mul_zero, Complex.ofReal_zero]

/-- Weyl's formula for spin one: `√2 sin 2θ = √2 sin θ · 2 cos θ`. -/
example (t : ℝ) :
    sineFun (((1 : ℕ) : ℤ) + 1) (t : AddCircle (2 * π)) =
      ((Real.sqrt 2 * Real.sin t * (2 * Real.cos t) : ℝ) : ℂ) := by
  rw [sineFun_weyl, SU2Haar.cheb_one]

/-- The first excited state, spin `1/2`, has energy `3τ/2`. -/
example (τ : ℝ) (hτ : 0 < τ) :
    fermionStep hτ (sF hτ 1) = ((Real.exp (-(3 * τ / 2)) : ℝ) : ℂ) • sF hτ 1 := by
  have e : -(τ * (((1 : ℕ) : ℝ) * ((1 : ℕ) + 2) / 2)) = -(3 * τ / 2) := by
    push_cast
    ring
  rw [fermionStep_sF, e]

/-- The fermion has the tables of the continuum SU(2) theory. -/
example (w : List (Symbol ℝ)) :
    (fermion 1 one_pos).table w = (Flux.su2Limit 1 zero_le_one).table w :=
  fermion_tables one_pos w

/-- The area law at `τ = 2`. -/
example (x y : ℝ) :
    (fermion 2 two_pos).table [some y, some x] =
      ((1/4 + Real.exp (-6) * Real.cos x * Real.cos y / 16 : ℝ) : ℂ) := by
  have h := fermion_pair two_pos x y
  rw [show -(3 * (2 : ℝ)) = -6 by norm_num] at h
  exact h

/-- The physical scaling `L = n = k + 1`, `β = (k + 1)²`: Wilson's SU(2) tables converge to the
fermion's tables at `τ = 1`. -/
example (w : List (Symbol ℝ)) :
    Tendsto (fun k : ℕ => (lattice (k + 1) (links (k + 1))
      (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)).table (Abelian.spread (k + 1) w)) atTop
      (𝓝 ((fermion 1 one_pos).table w)) := by
  have hβ : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hLn : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 2)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr (fun k => ?_)
    push_cast
    rw [eq_div_iff (by positivity)]
    ring
  exact lattice_fermion one_pos (β := fun k : ℕ => ((k : ℝ) + 1) ^ 2) (L := fun k => k + 1)
    (n := fun k => k + 1) (fun k => by positivity) (fun k => Nat.succ_pos k)
    (fun k => Nat.le_add_left 1 k) hβ hLn w

#print axioms Fermion.neg_preserving
#print axioms Fermion.mirror_vec
#print axioms Fermion.mirror_mirror
#print axioms Fermion.mirror_symm
#print axioms Fermion.oddPart_adjoint
#print axioms Fermion.oddPart_norm
#print axioms Fermion.oddFactor_le
#print axioms Fermion.oddStep_fourier
#print axioms Fermion.step_odd
#print axioms Fermion.fermionStep_pos
#print axioms Fermion.fermionStep_norm
#print axioms Fermion.cF_sq
#print axioms Fermion.sineFun_coe
#print axioms Fermion.sineFun_weyl
#print axioms Fermion.inner_sine
#print axioms Fermion.sF_orthonormal
#print axioms Fermion.fermionStep_sF
#print axioms Fermion.fprobe_fourier
#print axioms Fermion.A_sine
#print axioms Fermion.A_sF_zero
#print axioms Fermion.A_sF_succ
#print axioms Fermion.fermion
#print axioms Fermion.V_vac
#print axioms Fermion.V_T
#print axioms Fermion.V_A
#print axioms Fermion.fermion_tables
#print axioms Fermion.fermion_pair
#print axioms Fermion.lattice_fermion
#print axioms Fermion.oddPart_step
#print axioms Fermion.oddPart_oddPart
#print axioms Fermion.fermionStep_images
#print axioms Fermion.fermionStep_vec
#print axioms Fermion.kfun_odd
