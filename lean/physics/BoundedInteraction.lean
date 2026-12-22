import math.BoundedInteraction
import physics.NelsonStability

/-!
# A common weak-coupling interval at bounded interaction area

The lattice and enclosing torus are unrestricted. The support of the
interaction is allowed to vary with the lattice under one area bound.
No convergence of the field or of its moments is assumed in the estimate.
-/
namespace Theory.BoundedInteraction
open WickTail WickPolynomials StableTilt MeasureTheory ProbabilityTheory
open QuarticLattice QuarticGibbs NelsonStability Real LocalWickMoments LocalQuartic
noncomputable section
variable {n : ℕ} {m L t Z : ℝ} {w f : Site n → ℝ}

/-- A uniform interval of coupling constants works simultaneously for
every mesh. A unit fourth-order overlap fixes the signal normalization. -/
theorem uniform (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m t : ℝ} {w f : Site n → ℝ}, 1 ≤ m →
      ∀ hw : Local w L, (∀ i, |f i| ≤ 1) → 1 ≤ ∑ i, w i * f i^4 → 0 < t → t ≤ δ →
      (localGrid m w hw.nonneg).connected (probe n m f) t ≤ -12*t := by
  obtain ⟨Z,_,hz⟩ := NelsonStability.uniform (by norm_num : (0:ℝ) ≤ 2) hL
  let K := max 1 (bound L Z)
  have k : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min 1 (12/K),by positivity,?_⟩
  intro n m t w f hm hw hf ho ht hu
  have p := zero_lt_one.trans_le hm
  have l := hu.trans (min_le_left _ _)
  have r := (le_div_iff₀ k).mp (hu.trans (min_le_right _ _))
  let G := localGrid m w hw.nonneg
  let v := vector f
  have z := hz hm hw (show 0 ≤ 2*t by positivity) (by linarith)
  have b := (control hm hw hf ht.le z).trans (le_max_right (1:ℝ) _)
  have d := HermiteResponse.bound (derivatives G v) (probe n m f) (QuarticLattice.centered n m)
    (pairing p f) ht.le l
  have a : 1 ≤ top G v := ho
  refine d.trans ?_
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left b (sq_nonneg t)))
  change -(t)*(24*top G v) + t^2 * K ≤ _
  linarith only [mul_le_mul_of_nonneg_left r ht.le,mul_le_mul_of_nonneg_left a ht.le]

theorem square_signal :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m t : ℝ} {f : Site n → ℝ}, 1 ≤ m → Plateau f →
      (∀ i, |f i| ≤ 1) → 0 < t → t ≤ δ →
      (localGrid m (tile n) (unit n).nonneg).connected (probe n m f) t ≤ -12*t := by
  obtain ⟨δ,hδ,u⟩ := uniform (show (0:ℝ) < 1 by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro n m t f hm hp hf ht hu
  apply u hm (unit n) hf _ ht hu
  rw [← area n]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Finset.univ.map (square n)
  · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
    exact le_mul_of_one_le_right ((unit n).nonneg _) (one_le_pow₀ (hp k))
  · simp [tile,hi]

end
end Theory.BoundedInteraction
