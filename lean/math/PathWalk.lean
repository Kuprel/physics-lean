/-
Adapted from The Omega Institute's trureturing project (Apache-2.0).
Modified by extracting the relevant lemmas, changing imports and
namespaces, and porting to Lean 4.38. See ../licenses/NOTICE and ../licenses/Apache-2.0.txt.
Sources: Projectors, ProjectorMixing, EnergyEigenstateStationarity, TopEigenspace.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Tactic

/-! The path projector identities of Viren, arXiv:2612.12347v1, Lemma 2.4. -/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace Theory.PathWalk

noncomputable section

variable {N : ℕ}

def pathLabel (u : Fin N) : ℤ := (u.val : ℤ) + 1

private theorem label_bounds (u : Fin N) : 1 ≤ pathLabel u ∧ pathLabel u ≤ N := by
  unfold pathLabel
  omega

private theorem label_injective : Function.Injective (pathLabel (N := N)) := by
  intro u v h
  apply Fin.ext
  unfold pathLabel at h
  omega

private theorem label_rev (u : Fin N) : pathLabel u.rev = (N : ℤ) + 1 - pathLabel u := by
  unfold pathLabel
  simp only [Fin.val_rev]
  omega

/-- The Dirichlet sine mode at one-based mode and vertex labels. -/
def sine (r u : Fin N) : ℝ :=
  Real.sin ((pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1))

/-- The outer product of the sine mode with normalization factor `2 / (N + 1)`. -/
def projector (r : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  fun u v => (2 / ((N : ℝ) + 1)) * (sine r u * sine r v)

/-- The reversal permutation, sending one-based vertex `u` to `N + 1 - u`. -/
def reversal (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun u v => if u = v.rev then 1 else 0

/-- The matrix with every entry equal to one. -/
def allOnes (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun _ _ => 1

/-- Reversal sign of the mode with one-based label `r.val + 1`. -/
def modeSign (r : Fin N) : ℝ := (-1) ^ r.val

private def cosine (k : ℤ) (r : Fin N) : ℝ :=
  Real.cos ((k : ℝ) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1))

private theorem sum_cosine (N : ℕ) (k : ℤ) :
    (∑ r : Fin N, cosine k r) =
      if 2 * ((N : ℤ) + 1) ∣ k then (N : ℝ) else if 2 ∣ k then -1 else 0 := by
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  by_cases hk : 2 * ((N : ℤ) + 1) ∣ k
  · rw [ite_eq_left hk]
    obtain ⟨m, hm⟩ := hk
    have hc (r : Fin N) : cosine k r = 1 := by
      rw [cosine, hm, show (((2 * ((N : ℤ) + 1) * m : ℤ) : ℝ) *
          (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1)) =
          ((m * pathLabel r : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp]
      exact Real.cos_int_mul_two_pi _
    simp [hc]
  rw [ite_eq_right hk]
  let x : ℝ := (k : ℝ) * Real.pi / ((N : ℝ) + 1)
  have hs : Real.sin (x / 2) ≠ 0 := by
    intro hz
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
    have he : (k : ℝ) = ((2 * ((N : ℤ) + 1) * m : ℤ) : ℝ) := by
      push_cast
      dsimp [x] at hm
      field_simp at hm
      linear_combination -hm
    exact hk ⟨m, by exact_mod_cast he⟩
  have hsum : Real.sin (x / 2) * (∑ r : Fin N, cosine k r) =
      Real.sin ((N : ℝ) * x / 2) * Real.cos (((N : ℝ) - 1) * x / 2 + x) := by
    have h := Real.sin_mul_sum_cos N x x
    rw [← Fin.sum_univ_eq_sum_range] at h
    convert h using 2
    apply Finset.sum_congr rfl
    intro r _
    unfold cosine pathLabel x
    push_cast
    congr 1
    ring
  have ha : ((N : ℝ) - 1) * x / 2 + x = (k : ℝ) * Real.pi / 2 := by
    dsimp [x]
    field_simp
    ring
  have hb : (N : ℝ) * x / 2 = (k : ℝ) * Real.pi / 2 - x / 2 := by
    dsimp [x]
    field_simp
    ring
  have hz : Real.sin ((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi / 2) = 0 := by
    have h := Real.sin_two_mul ((k : ℝ) * Real.pi / 2)
    rw [show 2 * ((k : ℝ) * Real.pi / 2) = (k : ℝ) * Real.pi by ring,
      Real.sin_int_mul_pi] at h
    linarith
  have he : (∑ r : Fin N, cosine k r) = -Real.cos ((k : ℝ) * Real.pi / 2) ^ 2 := by
    apply mul_left_cancel₀ hs
    rw [hsum, ha, hb, Real.sin_sub]
    linear_combination Real.cos (x / 2) * hz
  rw [he]
  by_cases hp : 2 ∣ k
  · rw [ite_eq_left hp]
    obtain ⟨m, hm⟩ := hp
    rw [hm, show (((2 * m : ℤ) : ℝ) * Real.pi / 2) = (m : ℝ) * Real.pi by push_cast; ring]
    nlinarith [Real.sin_sq_add_cos_sq ((m : ℝ) * Real.pi), Real.sin_int_mul_pi m]
  · rw [ite_eq_right hp]
    have hm : k = 2 * (k / 2) + 1 := by omega
    rw [show (k : ℝ) * Real.pi / 2 = Real.pi / 2 + ((k / 2 : ℤ) : ℝ) * Real.pi by
      have hc : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hm
      conv_lhs => rw [hc]
      ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]
    simp

private theorem eq_zero_of_dvd_in_interval {q k : ℤ} (hlo : -q < k) (hhi : k < q)
    (hd : q ∣ k) : k = 0 := by
  by_cases hk : 0 ≤ k
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hk hhi hd
  · have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (m := -k) (n := q)
      (by omega) (by omega) (dvd_neg.mpr hd)
    omega

private theorem sine_product_sum (u v : Fin N) :
    (∑ r : Fin N, sine r u * sine r v) = if u = v then ((N : ℝ) + 1) / 2 else 0 := by
  have h : (∑ r : Fin N, sine r u * sine r v) =
      ((∑ r : Fin N, cosine (pathLabel u - pathLabel v) r) -
        (∑ r : Fin N, cosine (pathLabel u + pathLabel v) r)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    unfold sine cosine
    push_cast
    rw [show ((pathLabel u : ℝ) - (pathLabel v : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
        (pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1) -
        (pathLabel r : ℝ) * (pathLabel v : ℝ) * Real.pi / ((N : ℝ) + 1) by ring,
      show ((pathLabel u : ℝ) + (pathLabel v : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
        (pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1) +
        (pathLabel r : ℝ) * (pathLabel v : ℝ) * Real.pi / ((N : ℝ) + 1) by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [h, sum_cosine, sum_cosine]
  have hu := label_bounds u
  have hv := label_bounds v
  have ha : ¬ 2 * ((N : ℤ) + 1) ∣ pathLabel u + pathLabel v := by
    intro hd
    have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
    omega
  rw [ite_eq_right ha]
  by_cases huv : u = v
  · subst v
    have hp : 2 ∣ pathLabel u + pathLabel u := by omega
    simp [hp]
  · have hd : ¬ 2 * ((N : ℤ) + 1) ∣ pathLabel u - pathLabel v := by
      intro hd
      apply huv
      apply label_injective
      have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
      omega
    rw [ite_eq_right hd, ite_eq_right huv]
    have hp : 2 ∣ pathLabel u - pathLabel v ↔ 2 ∣ pathLabel u + pathLabel v := by omega
    simp [hp]

/-- The normalized sine projectors sum to the identity. -/
theorem sum_projectors (N : ℕ) : (∑ r : Fin N, projector r) = 1 := by
  ext u v
  simp only [Matrix.sum_apply, projector, Matrix.one_apply, ← Finset.mul_sum, sine_product_sum]
  by_cases h : u = v <;> simp [h, show (N : ℝ) + 1 ≠ 0 by positivity]

private theorem sine_rev (r u : Fin N) : sine r u.rev = modeSign r * sine r u := by
  unfold sine
  rw [label_rev]
  push_cast
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [show (pathLabel r : ℝ) * ((N : ℝ) + 1 - (pathLabel u : ℝ)) * Real.pi / ((N : ℝ) + 1) =
      ((r.val + 1 : ℕ) : ℝ) * Real.pi -
        (pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1) by
    unfold pathLabel
    push_cast
    field_simp, Real.sin_nat_mul_pi_sub]
  simp only [modeSign, pow_succ]
  ring

private theorem projector_rev (r u v : Fin N) : projector r u v.rev = modeSign r * projector r u v := by
  unfold projector
  rw [sine_rev]
  ring

/-- The projectors weighted by their reversal signs sum to the path reversal. -/
theorem sum_signed_projectors (N : ℕ) :
    (∑ r : Fin N, modeSign r • projector r) = reversal N := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← projector_rev, reversal]
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v.rev) (sum_projectors N)
  change (∑ r : Fin N, projector r) u v.rev = _ at h
  simpa only [Matrix.sum_apply, Matrix.one_apply] using h

private theorem sum_cosine_double (N : ℕ) (k : ℤ) :
    (∑ r : Fin N, cosine (2 * k) r) = if (N : ℤ) + 1 ∣ k then (N : ℝ) else -1 := by
  have he : 2 * ((N : ℤ) + 1) ∣ 2 * k ↔ (N : ℤ) + 1 ∣ k :=
    mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)
  rw [sum_cosine]
  simp [he]

private theorem cos_double (r u : Fin N) :
    cosine (2 * pathLabel u) r = 1 - 2 * (sine r u) ^ 2 := by
  unfold cosine sine
  push_cast
  rw [show (2 * (pathLabel u : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
      2 * ((pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1)) by ring,
    Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq ((pathLabel r : ℝ) * (pathLabel u : ℝ) * Real.pi / ((N : ℝ) + 1))]

private theorem cos_double_product (r u v : Fin N) :
    cosine (2 * pathLabel u) r * cosine (2 * pathLabel v) r =
      (cosine (2 * (pathLabel u - pathLabel v)) r + cosine (2 * (pathLabel u + pathLabel v)) r) / 2 := by
  unfold cosine
  push_cast
  rw [show (2 * ((pathLabel u : ℝ) - (pathLabel v : ℝ))) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
      (2 * (pathLabel u : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) -
      (2 * (pathLabel v : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) by ring,
    show (2 * ((pathLabel u : ℝ) + (pathLabel v : ℝ))) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) =
      (2 * (pathLabel u : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) +
      (2 * (pathLabel v : ℝ)) * (pathLabel r : ℝ) * Real.pi / ((N : ℝ) + 1) by ring,
      Real.cos_sub, Real.cos_add]
  ring

private theorem projector_sq_scaled (r u v : Fin N) :
    ((N : ℝ) + 1) ^ 2 * (projector r u v) ^ 2 =
      1 - cosine (2 * pathLabel u) r - cosine (2 * pathLabel v) r +
        (cosine (2 * (pathLabel u - pathLabel v)) r + cosine (2 * (pathLabel u + pathLabel v)) r) / 2 := by
  rw [← cos_double_product, cos_double, cos_double]
  unfold projector
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem dvd_label_diff (u v : Fin N) :
    (N : ℤ) + 1 ∣ pathLabel u - pathLabel v ↔ u = v := by
  have hu := label_bounds u
  have hv := label_bounds v
  constructor
  · intro hd
    apply label_injective
    have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
    omega
  · rintro rfl
    simp

private theorem dvd_label_sum (u v : Fin N) :
    (N : ℤ) + 1 ∣ pathLabel u + pathLabel v ↔ u = v.rev := by
  have hu := label_bounds u
  have hv := label_bounds v
  constructor
  · intro hd
    have hd' : (N : ℤ) + 1 ∣ pathLabel u + pathLabel v - ((N : ℤ) + 1) := dvd_sub hd (dvd_refl _)
    have hz := eq_zero_of_dvd_in_interval (by omega) (by omega) hd'
    apply label_injective
    rw [label_rev]
    omega
  · intro huv
    rw [huv, label_rev, sub_add_cancel]

/-- The diagonal part of the path mixing expansion is `(J + (I + R) / 2) / (N + 1)`. -/
theorem sum_hadamard_sq_projectors (N : ℕ) :
    (∑ r : Fin N, projector r ⊙ projector r) =
      (1 / ((N : ℝ) + 1)) • (allOnes N + (1 / 2 : ℝ) • (1 + reversal N)) := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.hadamard_apply, ← pow_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply, allOnes, Matrix.one_apply, reversal]
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
    (fun r _ => projector_sq_scaled r u v)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simp only [sum_cosine_double, dvd_label_diff, dvd_label_sum] at h
  have hu := label_bounds u
  have hv := label_bounds v
  have hn : ¬ (N : ℤ) + 1 ∣ pathLabel u := by
    intro hd
    have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
    omega
  have hn' : ¬ (N : ℤ) + 1 ∣ pathLabel v := by
    intro hd
    have := eq_zero_of_dvd_in_interval (by omega) (by omega) hd
    omega
  rw [ite_eq_right hn, ite_eq_right hn'] at h
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  rw [h]
  split_ifs <;> field_simp <;> ring

end

end Theory.PathWalk

open Matrix NormedSpace
open scoped Classical
set_option maxHeartbeats 800000
open scoped BigOperators Matrix
namespace Theory.PathWalk
noncomputable section
section
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix exponential acts on every eigenvector by the scalar exponential. -/
theorem exp_mulVec_of_eigenvector (A : Matrix n n ℂ) (v : n → ℂ) (μ : ℂ) (hv : A *ᵥ v = μ • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp μ • v := by
  have hp (k : ℕ) : A ^ k *ᵥ v = μ ^ k • v := by
    by_cases hz : v = 0
    · simp [hz]
    · have he : Module.End.HasEigenvector A.toLin' μ v :=
        ⟨Module.End.mem_eigenspace_iff.mpr hv, hz⟩
      simpa only [← Matrix.toLin'_pow, Matrix.toLin'_apply] using Module.End.HasEigenvector.pow_apply he k
  let L : Matrix n n ℂ →L[ℂ] (n → ℂ) :=
    { toLinearMap := (Matrix.mulVecBilin ℂ ℂ).flip v
      cont := continuous_id.matrix_mulVec continuous_const }
  have hsum := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have hscalar := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).smul_const v
  rw [← Complex.exp_eq_exp_ℂ] at hscalar
  apply HasSum.unique hsum
  change HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • A ^ k) *ᵥ v) _
  simpa only [smul_mulVec, hp, smul_smul, smul_eq_mul] using hscalar

end

noncomputable def nearestNeighborAverage {N : ℕ} (c : Fin N → ℝ) (m : Fin N) : ℝ :=
  ((if _h : 0 < m.val then
      c ⟨m.val - 1, lt_of_le_of_lt (Nat.sub_le ..) m.isLt⟩ else 0) +
    (if _h : m.val + 1 < N then c ⟨m.val + 1, _h⟩ else 0)) / 2

/-- The angle of the `k`th sine mode, using one-based mode number `k`. -/
noncomputable def modeAngle (N k : ℕ) : ℝ := (k : ℝ) * Real.pi / (N + 1 : ℝ)

/-- The unnormalized Dirichlet sine mode with one-based mode number `k`. -/
noncomputable def sineMode (N k : ℕ) : Fin N → ℝ :=
  fun i ↦ Real.sin ((i.val + 1) * modeAngle N k)

/-- Every finite Dirichlet sine mode satisfies the path-averaging eigenvector recurrence. -/
theorem sine_mode_eigenvector (N k : ℕ) (m : Fin N) :
    nearestNeighborAverage (sineMode N k) m =
      Real.cos (modeAngle N k) * sineMode N k m := by
  let theta := modeAngle N k
  have htrig (x : ℝ) :
      (Real.sin (x - theta) + Real.sin (x + theta)) / 2 =
        Real.cos theta * Real.sin x := by
    rw [Real.sin_sub, Real.sin_add]
    ring
  have hleft :
      (if _h : 0 < m.val then
          Real.sin (((((m.val - 1 : ℕ) : ℝ) + 1) * theta)) else 0) =
        Real.sin (m.val * theta) := by
    by_cases hl : 0 < m.val
    · simp only [hl, ↓reduceDIte]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ m.val)]
      norm_num
    · have hm0 : m.val = 0 := by omega
      simp [hm0]
  have hright :
      (if _h : m.val + 1 < N then
          Real.sin (((((m.val + 1 : ℕ) : ℝ) + 1) * theta)) else 0) =
        Real.sin ((m.val + 2) * theta) := by
    by_cases hr : m.val + 1 < N
    · simp only [hr, ↓reduceDIte]
      congr 1
      push_cast
      ring
    · have hm : m.val + 1 = N := by omega
      simp only [hr, ↓reduceDIte]
      symm
      have harg : (((m.val : ℝ) + 2) * theta) = (k : ℝ) * Real.pi := by
        dsimp [theta, modeAngle]
        have hmR : (m.val : ℝ) + 1 = N := by exact_mod_cast hm
        rw [show (m.val : ℝ) + 2 = (N : ℝ) + 1 by linarith]
        field_simp
      rw [harg]
      exact Real.sin_nat_mul_pi k
  change
    ((if _h : 0 < m.val then
        Real.sin (((((m.val - 1 : ℕ) : ℝ) + 1) * theta)) else 0) +
      (if _h : m.val + 1 < N then
        Real.sin (((((m.val + 1 : ℕ) : ℝ) + 1) * theta)) else 0)) / 2 =
      Real.cos theta * Real.sin (((m.val : ℝ) + 1) * theta)
  rw [hleft, hright]
  convert htrig (((m.val + 1 : ℕ) : ℝ) * theta) using 1 <;> push_cast <;> ring_nf

variable {N : ℕ}

/-- The eigenvalue at zero-based mode index `r`, with one-based label `r.val + 1`. -/
def eigenvalue (r : Fin N) : ℝ :=
  2 * Real.cos (((r.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1))

/-- The positive-sign continuous-time propagator of the actual path adjacency. -/
def walk (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  exp (((t : ℂ) * Complex.I) • (SimpleGraph.pathGraph N).adjMatrix ℂ)

/-- The entrywise squared modulus of the path propagator. -/
def mixingMatrix (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun u v => Complex.normSq (walk N t u v)

private theorem sine_eq_mode (r u : Fin N) : sine r u = sineMode N (r.val + 1) u := by
  unfold sine sineMode modeAngle pathLabel
  push_cast
  congr 1
  ring

private theorem path_left_sum (f : Fin N → ℂ) (u : Fin N) :
    (∑ j : Fin N, if j.val + 1 = u.val then f j else 0) =
      if _h : 0 < u.val then f ⟨u.val - 1, lt_of_le_of_lt (Nat.sub_le ..) u.isLt⟩ else 0 := by
  by_cases h : 0 < u.val
  · let v : Fin N := ⟨u.val - 1, lt_of_le_of_lt (Nat.sub_le ..) u.isLt⟩
    have hv (j : Fin N) : j.val + 1 = u.val ↔ j = v := by
      rw [Fin.ext_iff]
      dsimp [v]
      omega
    simp [h, hv, v]
  · have hv (j : Fin N) : j.val + 1 ≠ u.val := by omega
    simp [h, hv]

private theorem path_right_sum (f : Fin N → ℂ) (u : Fin N) :
    (∑ j : Fin N, if u.val + 1 = j.val then f j else 0) =
      if h : u.val + 1 < N then f ⟨u.val + 1, h⟩ else 0 := by
  by_cases h : u.val + 1 < N
  · let v : Fin N := ⟨u.val + 1, h⟩
    have hv (j : Fin N) : u.val + 1 = j.val ↔ j = v := by
      rw [Fin.ext_iff]
      exact eq_comm
    simp [h, hv, v]
  · have hv (j : Fin N) : u.val + 1 ≠ j.val := by have := j.isLt; omega
    simp [h, hv]

private theorem path_adj_apply (f : Fin N → ℂ) (u : Fin N) :
    ((SimpleGraph.pathGraph N).adjMatrix ℂ *ᵥ f) u =
      (if _h : 0 < u.val then f ⟨u.val - 1, lt_of_le_of_lt (Nat.sub_le ..) u.isLt⟩ else 0) +
      (if h : u.val + 1 < N then f ⟨u.val + 1, h⟩ else 0) := by
  rw [← path_left_sum, ← path_right_sum, ← Finset.sum_add_distrib]
  simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hl : j.val + 1 = u.val <;> by_cases hr : u.val + 1 = j.val
  · omega
  all_goals simp [hl, hr]

private def sineVec (r : Fin N) : Fin N → ℂ := fun u => (sine r u : ℂ)

private theorem sine_eigenvector (r : Fin N) :
    (SimpleGraph.pathGraph N).adjMatrix ℂ *ᵥ sineVec r = (eigenvalue r : ℂ) • sineVec r := by
  ext u
  rw [path_adj_apply]
  have h := sine_mode_eigenvector N (r.val + 1) u
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  simp only [sineVec, sine_eq_mode, Pi.smul_apply, smul_eq_mul]
  unfold nearestNeighborAverage at hc
  have he : eigenvalue r = 2 * Real.cos (modeAngle N (r.val + 1)) := by
    simp [eigenvalue, modeAngle]
  rw [he]
  push_cast at hc ⊢
  by_cases hl : 0 < u.val <;> by_cases hr : u.val + 1 < N <;>
    simp only [hl, hr, dite_true, dite_false, Complex.ofReal_zero] at hc ⊢ <;>
    linear_combination 2 * hc

open scoped Matrix.Norms.L2Operator in
private theorem walk_mulVec (r : Fin N) (t : ℝ) :
    walk N t *ᵥ sineVec r =
      Complex.exp (((t : ℂ) * Complex.I) * (eigenvalue r : ℂ)) • sineVec r := by
  unfold walk
  apply exp_mulVec_of_eigenvector
  rw [smul_mulVec, sine_eigenvector, smul_smul]

private theorem cast_sum_projectors (u v : Fin N) :
    (∑ r : Fin N, (projector r u v : ℂ)) = if u = v then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) (sum_projectors N)
  change (∑ r : Fin N, projector r) u v = _ at h
  simp only [Matrix.sum_apply, Matrix.one_apply] at h
  rw [← Complex.ofReal_sum, h]
  split_ifs <;> simp

private theorem walk_entry (t : ℝ) (u v : Fin N) :
    walk N t u v = ∑ r : Fin N, Complex.exp (((t : ℂ) * Complex.I) * (eigenvalue r : ℂ)) *
      (projector r u v : ℂ) := by
  calc
    walk N t u v = ∑ j : Fin N, walk N t u j * (if j = v then 1 else 0) := by simp
    _ = ∑ j : Fin N, walk N t u j * ∑ r : Fin N, (projector r j v : ℂ) := by
      simp_rw [cast_sum_projectors]
    _ = ∑ r : Fin N, ∑ j : Fin N, walk N t u j * (projector r j v : ℂ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have h := congrFun (walk_mulVec r t) u
      simp only [mulVec, dotProduct, sineVec, Pi.smul_apply, smul_eq_mul] at h
      unfold projector
      push_cast
      calc
        _ = (∑ j : Fin N, walk N t u j * (sine r j : ℂ)) *
            ((2 / ((N : ℂ) + 1)) * (sine r v : ℂ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [h]; ring

private theorem phase_entry (t : ℝ) (r u v : Fin N) :
    Complex.exp (((t : ℂ) * Complex.I) * (eigenvalue r : ℂ)) * (projector r u v : ℂ) =
      ((Real.cos (t * eigenvalue r) : ℂ) + (Real.sin (t * eigenvalue r) : ℂ) * Complex.I) *
        (projector r u v : ℂ) := by
  rw [show (t : ℂ) * Complex.I * (eigenvalue r : ℂ) = ((t * eigenvalue r : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem mixing_expansion (t : ℝ) (u v : Fin N) :
    mixingMatrix N t u v = ∑ r : Fin N, ∑ s : Fin N,
      Real.cos ((eigenvalue r - eigenvalue s) * t) * (projector r u v * projector s u v) := by
  change Complex.normSq (walk N t u v) = _
  rw [Complex.normSq_apply, walk_entry]
  simp_rw [phase_entry]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_add, add_zero, sub_zero, mul_one]
  simp only [Fintype.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [show (eigenvalue r - eigenvalue s) * t = t * eigenvalue r - t * eigenvalue s by ring,
    Real.cos_sub]
  ring

/-- The prescribed moment, using parity of the zero-based mode indices. -/
def targetMoment (r s : Fin N) : ℝ :=
  if r = s then 1 else if r.val % 2 = s.val % 2 then -(1 / (N : ℝ)) else 0

private theorem target_decomposition (hN : (N : ℝ) ≠ 0) (r s : Fin N) :
    targetMoment r s = (((N : ℝ) + 1) / N) * (if r = s then 1 else 0) -
      (1 + modeSign r * modeSign s) / (2 * N) := by
  have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
  have hs : s.val % 2 = 0 ∨ s.val % 2 = 1 := by omega
  by_cases he : r = s
  · subst s
    rcases hr with hr | hr <;>
      simp [targetMoment, modeSign, neg_one_pow_eq_pow_mod_two r.val, hr] <;>
      field_simp <;> ring
  · rcases hr with hr | hr <;> rcases hs with hs | hs <;>
      simp [targetMoment, he, modeSign, neg_one_pow_eq_pow_mod_two r.val,
        neg_one_pow_eq_pow_mod_two s.val, hr, hs] <;> ring

theorem sum_target (hN : (N : ℝ) ≠ 0) (u v : Fin N) :
    (∑ r : Fin N, ∑ s : Fin N, targetMoment r s * (projector r u v * projector s u v)) =
      1 / (N : ℝ) := by
  let p : Fin N → ℝ := fun r => projector r u v
  have hi := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) (sum_projectors N)
  change (∑ r : Fin N, projector r) u v = _ at hi
  have hr := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) (sum_signed_projectors N)
  change (∑ r : Fin N, modeSign r • projector r) u v = _ at hr
  have hd := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v)
    (sum_hadamard_sq_projectors N)
  change (∑ r : Fin N, projector r ⊙ projector r) u v = _ at hd
  simp only [Matrix.sum_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.hadamard_apply, ← pow_two, allOnes, reversal] at hi hr hd
  change (∑ r : Fin N, ∑ s : Fin N, targetMoment r s * (p r * p s)) = 1 / (N : ℝ)
  have hdiag :
      (∑ r : Fin N, ∑ s : Fin N, (if r = s then (1 : ℝ) else 0) * p r * p s) =
        ∑ r : Fin N, (p r) ^ 2 := by
    apply Finset.sum_congr rfl
    intro r _
    simp_rw [ite_mul, one_mul, zero_mul]
    simp [pow_two]
  calc
    _ = ∑ r : Fin N, ∑ s : Fin N,
        ((((N : ℝ) + 1) / N) * ((if r = s then 1 else 0) * p r * p s) -
          (p r * p s + (modeSign r * p r) * (modeSign s * p s)) / (2 * N)) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [target_decomposition hN]
      ring
    _ = (((N : ℝ) + 1) / N) * (∑ r : Fin N, (p r) ^ 2) -
        ((∑ r : Fin N, p r) ^ 2 + (∑ r : Fin N, modeSign r * p r) ^ 2) / (2 * N) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_add_distrib, hdiag, ← Finset.sum_mul, ← pow_two]
    _ = _ := by
      dsimp only [p]
      rw [hi, hr, hd]
      have hq : (N : ℝ) + 1 ≠ 0 := by positivity
      split_ifs <;> field_simp <;> ring

/-- The full ordered-pair moments imply uniform mixing at every vertex pair. -/
theorem uniform_average_mixing_of_moments {k : ℕ} (t w : Fin k → ℝ)
    (hm : ∀ r s : Fin N, (∑ j, w j * Real.cos ((eigenvalue r - eigenvalue s) * t j)) =
      targetMoment r s) (u v : Fin N) :
    (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt))
  calc
    _ = ∑ j : Fin k, ∑ r : Fin N, ∑ s : Fin N,
        (w j * Real.cos ((eigenvalue r - eigenvalue s) * t j)) *
          (projector r u v * projector s u v) := by
      simp_rw [mixing_expansion, Finset.mul_sum, mul_assoc]
    _ = ∑ r : Fin N, ∑ s : Fin N, ∑ j : Fin k,
        (w j * Real.cos ((eigenvalue r - eigenvalue s) * t j)) *
          (projector r u v * projector s u v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, hm]
      exact sum_target hN u v

end
end Theory.PathWalk
