import math.WickPatches
import physics.GreenContinuity

namespace Theory.WickPatches
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
open GaussianVertex (Centered)
open WickProjection (W obs contraction)
open StableTilt (Observable)
open ProbabilityTheory MeasureTheory
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  {μ : Measure D} [IsGaussian μ]

variable {w : I → ℝ} {d : J → ℝ} {p : J → I → ℝ} {ε : ℝ}

open QuarticLattice (Site law grid spacing)
open BulkDistribution (point)

/-- One patch diameter suffices for all meshes, volumes, patch counts
and masses at least one. The error in mean square is per unit area. -/
theorem uniform {η : ℝ} (h : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m : ℝ}, 1 ≤ m →
      ∀ {K : Type} [Fintype K] {w : Site n → ℝ} {d : K → ℝ} {p : K → Site n → ℝ},
      (∀ i, w i ≤ spacing n^2) → Cover w d p → Small p δ →
        (∫ x, (action (law n m) w (grid n m).field x -
          action (law n m) d (average p (grid n m).field) x)^2 ∂law n m) ≤
          (∑ i, w i) * η := by
  obtain ⟨δ,b,v⟩ := GreenContinuity.local_cubic (div_pos h (by norm_num : (0:ℝ) < 192))
  refine ⟨δ,b,?_⟩
  intro n m hm K inst w d p hw u s
  have hp := zero_lt_one.trans_le hm
  have t (i j : Site n) : cov[(grid n m).field i,(grid n m).field j; law n m] =
      MassiveGreen.green m j i :=
    covariance_eval_multivariateGaussian (QuarticLattice.positive n hp).inv.posSemidef i j
  refine (error (QuarticLattice.centered n m) u (grid n m).field (ε := η/192) ?_).trans_eq
    (by ring)
  intro a i j hi hj
  simp_rw [t]
  refine le_trans ?_ (v hm w hw i j (s a i j hi hj))
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _)
    (pow_nonneg (MassiveGreen.nonneg hp _ _) _)) (u.pos k)

end
end Theory.WickPatches

namespace Theory.CappedWeight
open Filter Topology MeasureTheory Real Finset
open StableTilt (Stable Observable)
noncomputable section

open QuarticLattice WickTail NelsonStability QuarticPressure
open WickPatches (Cover Small action average)
open UniformClustering (radius)
variable {m t L ε : ℝ} {n : ℕ} {w : Site n → ℝ}

theorem partition_bound (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L) :
    Z m t w hw.nonneg ≤ exp (price*t*L) := by
  have a := ratio hm ht hs (le_refl (0:ℝ)) hw.nonneg hw.cell hw.nonneg
  simp only [TiltedProjection.zero,mul_one,zero_mul,zero_sub,abs_neg] at a
  simp_rw [abs_of_nonneg (mul_nonneg ht (hw.nonneg _)),← mul_sum] at a
  rw [mul_assoc]
  exact a.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw.area ht) price_pos.le))

/-- Given an area budget and target accuracy, fix the cap first and
then the patch diameter. Both work uniformly through cutoff removal. -/
theorem uniform (ht : 0 ≤ t) (hs : 2*t ≤ radius) (hl : 0 ≤ L) (he : 0 < ε) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {n : ℕ} {m : ℝ}, 1 ≤ m → ∀ {J : Type} [Fintype J] {w : Site n → ℝ}
      {d : J → ℝ} {p : J → Site n → ℝ}, Local w L → Cover w d p → Small p δ →
        (∫ x, |exp (-t * action (law n m) w (grid n m).field x) -
          min K (exp (-t * coarse m d p x))| ∂law n m) ≤ ε := by
  let B := exp (price*(2*t)*L)
  let K := (B+2)/ε
  let A := (K^2*t)^2
  have b : 0 < B := exp_pos _
  have k : 0 < K := div_pos (by positivity) he
  have a : 0 ≤ A := sq_nonneg _
  have q : 0 < A*L+1 := by positivity
  obtain ⟨δ,r,z⟩ := WickPatches.uniform (inv_pos.mpr q)
  refine ⟨K,δ,k,r,?_⟩
  intro n m hm J inst w d p hw u s
  let V := (localGrid m w hw.nonneg).action
  let U := coarse m d p
  have c : Observable (law n m) U := WickPatches.observable _ _ _
  have h : Stable (law n m) V := (localGrid m w hw.nonneg).stable
  have x : (∫ y, (V y - U y)^2 ∂law n m) ≤ L * (A*L+1)⁻¹ :=
    (z hm hw.cell u s).trans (mul_le_mul_of_nonneg_right hw.area (inv_pos.mpr q).le)
  have e : A * (L * (A*L+1)⁻¹) ≤ 1 := by
    rw [← mul_assoc,← div_eq_mul_inv,div_le_one q]
    linarith
  apply le_of_mul_le_mul_left _ k
  refine (integrated h c ht k).trans ?_
  have j : QuarticPressure.partition (law n m) V (2*t) ≤ B :=
    partition_bound hm (by positivity) hs hw
  have y : K*ε = B+2 := div_mul_cancel₀ _ he.ne'
  rw [y]
  exact (add_le_add (add_le_add j le_rfl) ((mul_le_mul_of_nonneg_left x a).trans e)).trans_eq
    (by ring)

end
end Theory.CappedWeight
