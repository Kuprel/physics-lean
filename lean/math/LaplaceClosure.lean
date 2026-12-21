import math.LaplaceMeasure

/-!
# Operations preserving positivity on exponential tests

No restriction on the coefficients other than the exponential
inequality itself is needed. The underlying measures need not have a
uniform bound on their total masses.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
variable {F G : ℝ → ℝ} {μ : Measure ℝ}

theorem Represents.positive (u : Represents F μ) : Positive F := by
  intro ι s t a p b
  have e (i) (h : i ∈ s) : a i * F (t i) =
      ∫ E, a i * Real.exp (-t i * E) ∂μ := by
    rw [u.value _ (p _ h),integral_const_mul]
  rw [Finset.sum_congr rfl e,← integral_finsetSum _ (fun i h => (u.finite _ (p _ h)).const_mul _)]
  exact integral_nonneg_of_ae (u.support.mono b)

theorem limit {X : Type*} {l : Filter X} [l.NeBot] {f : X → ℝ → ℝ}
    (p : ∀ᶠ n in l, Positive (f n))
    (t : ∀ r : ℝ, 0 < r → Tendsto (fun n => f n r) l (𝓝 (F r))) : Positive F := by
  intro ι s r a u b
  exact ge_of_tendsto (tendsto_finsetSum s (fun i h => (t _ (u _ h)).const_mul (a i)))
    (p.mono fun _ d => d s r a u b)

theorem Positive.congr (p : Positive F) (e : ∀ r : ℝ, 0 < r → F r = G r) :
    Positive G := by
  intro ι s t a h b
  exact (p s t a h b).trans_eq (Finset.sum_congr rfl fun i hi => congrArg (a i * ·) (e _ (h _ hi)))

theorem Positive.scale (p : Positive F) {c : ℝ} (h : 0 ≤ c) : Positive (fun t => c * F t) := by
  intro ι s t a u b
  have k := mul_nonneg h (p s t a u b)
  rw [Finset.mul_sum] at k
  exact k.trans_eq (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

theorem Positive.drop (p : Positive F) {h : ℝ} (b : 0 ≤ h) :
    Positive (fun t => F t - F (t+h)) := by
  intro ι s t a u e
  let v (z : ι × Bool) := if z.2 then t z.1 else t z.1 + h
  let w (z : ι × Bool) := if z.2 then a z.1 else -a z.1
  have r (f : ℝ → ℝ) : (∑ z ∈ s ×ˢ Finset.univ, w z * f (v z)) =
      ∑ i ∈ s, a i * (f (t i) - f (t i+h)) := by
    rw [Finset.sum_product]
    simp [v,w,mul_add,sub_eq_add_neg]
  rw [← r F]
  apply p
  · intro z hz
    have d := u z.1 (Finset.mem_product.mp hz).1
    unfold v
    split
    · exact d
    exact add_pos_of_pos_of_nonneg d b
  intro E q
  rw [r (fun t => Real.exp (-t * E))]
  have d : 0 ≤ 1 - Real.exp (-h * E) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b) q))
  have j := mul_nonneg (e E q) d
  rw [Finset.sum_mul] at j
  apply j.trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_add,add_mul,Real.exp_add]
  ring

theorem Positive.nonneg (p : Positive F) (t : ℝ) (a : 0 < t) : 0 ≤ F t := by
  simpa using p (Finset.univ : Finset Unit) (fun _ => t) (fun _ => 1) (fun _ _ => a)
    (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_one (Real.exp_pos _).le)

theorem Positive.antitone (p : Positive F) : AntitoneOn F (Ioi 0) := by
  intro t a u _ h
  have b := Positive.nonneg (p.drop (sub_nonneg.mpr h)) t a
  rw [add_sub_cancel] at b
  exact sub_nonneg.mp b

theorem Positive.continuous (p : Positive F) : ContinuousOn F (Ioi 0) := by
  obtain ⟨ν,u⟩ := represent p
  intro t a
  have b : 0 < t := a
  have d : Tendsto (fun r => ∫ E, Real.exp (-r * E) ∂ν) (𝓝 t)
      (𝓝 (∫ E, Real.exp (-t * E) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun _ => by fun_prop) ?_ (u.finite _ (half_pos b)) ?_
    · filter_upwards [le_mem_nhds (half_lt_self b)] with r hr
      filter_upwards [u.support] with E h
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hr) h
    exact ae_of_all _ fun E => by simpa using
      (show Continuous (fun r : ℝ => Real.exp (-r * E)) by fun_prop).tendsto t
  rw [ContinuousWithinAt,u.value _ b]
  apply (d.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (u.value _ hr).symm

end
end Theory.LaplaceTests
