import FromAxioms.ResetMode

/-!
# Differentiating the vacuum smeared against a local mode

The regulator can be any continuous convolution kernel. Transfer the
derivative to the mode. Compact support and the two vanishing boundary
values are important here.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def smear (K f : ℝ → ℝ) (v : ℝ) := ∫ w in (0:ℝ)..1, K (v-w)*f w

theorem shift {v : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) (K : ℝ → ℝ)
    {f : ℝ → ℝ} (hf : ∀ w ∉ Ioc (0:ℝ) 1, f w = 0) :
    smear K f v = ∫ t in (-2:ℝ)..2, K t*f (v-t) := by
  let A := fun w => K (v-w)*f w
  have hs : Function.support A ⊆ Ioc (0:ℝ) 1 := by
    intro w hw
    by_contra hn
    exact hw (by simp [A,hf w hn])
  have ht : Function.support A ⊆ Ioc (v-2) (v-(-2)) :=
    hs.trans (Ioc_subset_Ioc (by linarith [hv.2]) (by linarith [hv.1]))
  have eq := intervalIntegral.integral_comp_sub_left (a := (-2:ℝ)) (b := 2) A v
  simp only [A,sub_sub_cancel] at eq
  change (∫ w in (0:ℝ)..1, A w) = _
  rw [eq,intervalIntegral.integral_eq_integral_of_support_subset hs,
    intervalIntegral.integral_eq_integral_of_support_subset ht]

theorem smear_deriv {K : ℝ → ℝ} (hk : Continuous K) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (smear K pulse) (smear K rate v) v := by
  let F := fun x t => K t * pulse (x-t)
  let D := fun x t => K t * rate (x-t)
  have hc (x : ℝ) : Continuous (F x) := hk.mul
    (pulse_cont.comp (continuous_const.sub continuous_id))
  have he : Continuous (D v) := hk.mul (rate_cont.comp (continuous_const.sub continuous_id))
  have h₁ : v ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hf (w : ℝ) (hw : w ∉ Ioc (0:ℝ) 1) : pulse w = 0 ∧ rate w = 0 := by
    by_cases he : w = 0
    · simp [he,pulse,q,rate]
    exact support (fun h => hw ⟨lt_of_le_of_ne h.1 (Ne.symm he),h.2⟩)
  have ha := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (-2:ℝ)) (b := 2) (μ := volume) (x₀ := v) (F := F) (F' := D)
    (bound := fun t => ‖K t‖ * 2) univ_mem
    (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    ((hc v).intervalIntegrable _ _) he.aestronglyMeasurable
    (Eventually.of_forall fun t _ x _ => by
      rw [show D x t = _ from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_left (rate_bound _) (norm_nonneg _))
    ((hk.norm.mul continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun t _ x _ => by
      simpa [F,D] using! ((pulse_rate (x-t)).comp x ((hasDerivAt_id' x).sub_const t)).const_mul (K t))
  rw [shift h₁ K (fun w hw => (hf w hw).2)]
  apply ha.2.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h₁] with x hx
  exact shift hx K (fun w hw => (hf w hw).1)


end
end FromAxioms.LocalReset
