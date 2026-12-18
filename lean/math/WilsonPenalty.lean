import math.WilsonSelection

/-!
# A continuous quantitative penalty for families of rotations

The worst unit input still loses the square of the guaranteed
displacement, up to a numerical factor.
-/

set_option autoImplicit false

namespace Theory.WilsonWalk
noncomputable section
open Set Metric
open scoped Classical

variable {E G I : Type} [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] [Nonempty I]
  (A : G → E →ₗᵢ[ℝ] E) (c : Continuous (fun p : G × E => A p.1 p.2))


def remaining (A : G → E →ₗᵢ[ℝ] E) (c : Continuous (fun p : G × E => A p.1 p.2)) :
    C(I → G,C(sphere (0 : E) 1,ℝ)) := by
  let f (i : I) (w : (I → G) × sphere (0 : E) 1) :=
    ‖w.2.val + A (w.1 i) w.2.val‖
  have d (i : I) : Continuous (f i) := by
    have v := continuous_subtype_val.comp (continuous_snd (X := I → G)
      (Y := sphere (0 : E) 1))
    exact (v.add (c.comp (((continuous_apply i).comp continuous_fst).prodMk v))).norm
  exact ContinuousMap.curry
    ⟨fun p => Finset.univ.inf' Finset.univ_nonempty (fun i => f i p),
      Continuous.finset_inf'_apply (f := f) Finset.univ_nonempty (fun i _ => d i)⟩

def turnLoss (A : G → E →ₗᵢ[ℝ] E) (c : Continuous (fun p : G × E => A p.1 p.2)) :
    C(I → G,ℝ) := ⟨fun H => 1-‖remaining A c H‖/2,by fun_prop⟩

theorem turnLoss_bound (H : I → G) {b : ℝ} (h : b ≤ 1)
    (t : ∀ v : E, ‖v‖ = 1 → ∃ i, ‖v+A (H i) v‖ ≤ 2-2*b) :
    b ≤ turnLoss A c H := by
  have z : ‖remaining A c H‖ ≤ 2-2*b := by
    apply ((remaining A c H).norm_le (by linarith)).mpr
    intro v
    obtain ⟨i,d⟩ := t v.val (mem_sphere_zero_iff_norm.mp v.property)
    let f (j : I) := ‖v.val+A (H j) v.val‖
    change ‖Finset.univ.inf' Finset.univ_nonempty f‖ ≤ _
    rw [Real.norm_of_nonneg (Finset.le_inf' _ _ (fun _ _ => norm_nonneg _))]
    exact (Finset.inf'_le f (Finset.mem_univ i)).trans d
  change b ≤ 1-‖remaining A c H‖/2
  linarith

theorem turnLoss_range (H : I → G) : turnLoss A c H ∈ Icc 0 1 := by
  refine ⟨turnLoss_bound A c H zero_le_one ?_,?_⟩
  · intro v e
    let i := Classical.arbitrary I
    refine ⟨i,(norm_add_le _ _).trans ?_⟩
    rw [LinearIsometry.norm_map,e]
    norm_num
  · change 1 - ‖remaining A c H‖/2 ≤ 1
    exact sub_le_self _ (by positivity)

theorem turnLoss_attained (H : I → G) (v : E) :
    ∃ i, ‖v+A (H i) v‖ ≤ (2-2*turnLoss A c H)*‖v‖ := by
  by_cases e : v = 0
  · exact ⟨Classical.arbitrary I,by simp [e]⟩
  have p := norm_pos_iff.mpr e
  let w : sphere (0:E) 1 := ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne'])⟩
  let f (j : I) := ‖w.val + A (H j) w.val‖
  obtain ⟨i,_,q⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have r : (remaining A c H) w = f i := q
  have z := (remaining A c H).norm_coe_le_norm w
  rw [r,Real.norm_of_nonneg (show 0 ≤ f i from norm_nonneg _)] at z
  change ‖‖v‖⁻¹ • v + A (H i) (‖v‖⁻¹ • v)‖ ≤ _ at z
  rw [map_smul,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    inv_mul_le_iff₀ p,mul_comm ‖v‖] at z
  exact ⟨i,by rw [show 2-2*turnLoss A c H = ‖remaining A c H‖ by
    change 2-2*(1-‖remaining A c H‖/2) = _; ring]; exact z⟩

theorem movement_le_turnLoss {H : I → G} {r : ℝ} (z : 0 ≤ r) (l : r ≤ 1)
    (t : ∀ v : E, ∃ i, r*‖v‖ ≤ ‖A (H i) v-v‖) : r^2/8 ≤ turnLoss A c H := by
  apply turnLoss_bound A c H (by nlinarith)
  intro v e
  obtain ⟨i,p⟩ := t v
  rw [e,mul_one,norm_sub_rev] at p
  refine ⟨i,?_⟩
  have d := parallelogram_law_with_norm ℝ v (A (H i) v)
  rw [LinearIsometry.norm_map,e] at d
  nlinarith only [sq_le_sq₀ z (norm_nonneg _) |>.mpr p,d,sq_nonneg (‖v+A (H i) v‖ - 2)]


theorem select_penalty {J : Type} [Fintype J] [Nonempty J] (H : I → J → G)
    {ε : ℝ} (p : 0 < ε) (q : ε ≤ 1) (d : Module.finrank ℝ E ≤ Fintype.card I)
    (t : ∀ i (v : E), ∃ j, ε * ‖v‖ ≤ ‖A (H i j) v - v‖) :
    ∃ σ : I → J, (ε/3^Fintype.card I)^2/8 ≤ turnLoss A c (fun i => H i (σ i)) := by
  let B (i : I) (j : J) := (A (H i j)).toLinearMap - LinearMap.id
  obtain ⟨σ,u⟩ := simultaneous B p t d
  have b : ε/3^Fintype.card I ≤ 1 := div_le_one_of_le₀
    (q.trans (one_le_pow₀ (by norm_num))) (by positivity)
  exact ⟨σ,movement_le_turnLoss A c (by positivity) b u⟩


end
end Theory.WilsonWalk
