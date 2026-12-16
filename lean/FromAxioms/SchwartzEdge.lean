import FromAxioms.WeakEdge

/-!
# Tempered boundary values along a tube direction

This argument applies in any finite dimension. Integration by parts
transfers the normal derivative to the Schwartz test in a fixed real
direction. Polynomial estimates at positive depth control the integrals.
-/
namespace FromAxioms.SchwartzEdge
open MeasureTheory Set Filter Topology LineDeriv Complex
open scoped SchwartzMap
noncomputable section

variable {E : Type} [NormedAddCommGroup E]

def weight (d : ℕ) (x : E) := 1+‖x‖^d
theorem wp (d : ℕ) (x : E) : 0 ≤ weight d x := by unfold weight; positivity

variable [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

def pairing (F : ℝ → E → ℂ) (p : 𝓢(E,ℂ)) (y : ℝ) := ∫ x, p x * F y x

def tangent (v : E) (F : ℝ → E → ℂ) (y : ℝ) (x : E) := fderiv ℝ (F y) x v

structure Family (F : ℝ → E → ℂ) (v : E) (d : ℕ) : Prop where
  smooth : ∀ y, 0 < y → Differentiable ℝ (F y)
  transport : ∀ y, 0 < y → ∀ x, HasDerivAt (fun t => F t x) (-I*tangent v F y x) y
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, 0 < y → y ≤ 1 → ∀ x, ‖F y x‖*y^d ≤ B*weight d x
  slopes : ∀ y, 0 < y → y ≤ 1 → ∃ B : ℝ, ∀ᶠ t in 𝓝 y, ∀ x, ‖tangent v F t x‖ ≤ B*weight d x

variable {F : ℝ → E → ℂ} {v : E} {d : ℕ}

theorem dominated (p : 𝓢(E,ℂ)) (d : ℕ) :
    Integrable (fun x => ‖p x‖ * weight d x) := by
  simp_rw [weight,mul_add,mul_one,mul_comm ‖p _‖]
  exact
    (p.integrable (μ := volume)).norm.add (p.integrable_pow_mul volume d)

private theorem envelope (d : ℕ) :
    ∃ A : 𝓢(E,ℂ) → ℝ, Continuous A ∧ A 0 = 0 ∧
      ∀ p : 𝓢(E,ℂ), (∫ x, ‖x‖^d*‖p x‖) ≤ A p := by
  let μ := (volume : Measure E)
  let n := μ.integrablePower
  let C := (2:ℝ)^n * ∫ x : E, (1+‖x‖)^(-(n:ℝ))
  have k (j : ℕ) : Continuous (fun p : 𝓢(E,ℂ) => SchwartzMap.seminorm ℝ j 0 p) :=
    (schwartz_withSeminorms ℝ E ℂ).continuous_seminorm (j,0)
  refine ⟨fun p => C*(SchwartzMap.seminorm ℝ 0 0 p+SchwartzMap.seminorm ℝ (d+n) 0 p),
    continuous_const.mul ((k _).add (k _)),by simp,fun p => ?_⟩
  simpa [C,n,μ] using SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ μ p d 0

theorem majorant (d : ℕ) :
    ∃ A : 𝓢(E,ℂ) → ℝ, Continuous A ∧ A 0 = 0 ∧
      ∀ p : 𝓢(E,ℂ), (∫ x, ‖p x‖ * weight d x) ≤ A p := by
  obtain ⟨L,c,r,u⟩ := envelope (E := E) 0
  obtain ⟨R,e,s,w⟩ := envelope (E := E) d
  refine ⟨fun p => L p + R p,c.add e,by simp [r,s],fun p => ?_⟩
  simp_rw [weight,mul_add,mul_one,mul_comm ‖p _‖]
  rw [integral_add p.integrable.norm (p.integrable_pow_mul volume d)]
  exact add_le_add (by simpa using u p) (w p)

theorem integrable (h : Family F v d) (p : 𝓢(E,ℂ)) {y : ℝ} (hy : 0 < y) (q : y ≤ 1) :
    Integrable (fun x => p x * F y x) := by
  obtain ⟨B,_,u⟩ := h.bound
  apply ((dominated p d).mul_const (B/y^d)).mono'
    (p.continuous.mul (h.smooth _ hy).continuous).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Pi.mul_apply,norm_mul,mul_assoc,← mul_div_assoc,mul_comm (weight _ _)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (u y hy q x)) (norm_nonneg _)

theorem control (h : Family F v d) : WeakEdge.Control (pairing F) d := by
  obtain ⟨B,b,u⟩ := h.bound
  obtain ⟨A,c,r,w⟩ := majorant (E := E) d
  refine ⟨fun p => A p * B,c.mul continuous_const,by simp [r],fun p =>
    ⟨mul_nonneg ((integral_nonneg fun x => mul_nonneg (norm_nonneg _) (wp d x)).trans (w p)) b,
      fun y hy q => ?_⟩⟩
  refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_pos hy d).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (w p) b))
  rw [← integral_mul_const,← integral_mul_const]
  refine integral_mono ((integrable h p hy q).norm.mul_const _) ((dominated p d).mul_const B)
    (fun x => ?_)
  simp only [norm_mul,mul_assoc]
  rw [mul_comm (weight _ _) B]
  exact mul_le_mul_of_nonneg_left (u y hy q x) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem measurable_slope (h : Family F v d) {y : ℝ} (hy : 0 < y) :
    AEStronglyMeasurable (fun x => -I*tangent v F y x) volume := by
  let u (s : ℝ) (x : E) := s⁻¹ • (F (y+max 0 s) x - F y x)
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (f := u)
    (fun s => ?_) (Eventually.of_forall fun x => ?_)
  · exact (((h.smooth _ (add_pos_of_pos_of_nonneg hy (le_max_left 0 s))).continuous.sub
      (h.smooth _ hy).continuous).const_smul (s⁻¹ : ℝ)).aestronglyMeasurable
  · refine ((h.transport y hy x).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [u,max_eq_right (le_of_lt (show 0 < s from hs))]

def testDerivative (v : E) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ) := lineDerivOpCLM ℂ _ v

theorem derivative (h : Family F v d) (p : 𝓢(E,ℂ)) (y : ℝ) (hy : 0 < y) (q : y ≤ 1) :
    HasDerivAt (pairing F p) (I * pairing F (testDerivative v p) y) y := by
  obtain ⟨B,b⟩ := h.slopes y hy q
  let S := {t : ℝ | 0 < t ∧ ∀ x, ‖tangent v F t x‖ ≤ B*weight d x}
  have s : S ∈ 𝓝 y := inter_mem (lt_mem_nhds hy) b
  have a := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => p x * F t x) (F' := fun t x => p x * (-I*tangent v F t x)) s
    (by filter_upwards [s] with t ht using
      (p.continuous.mul (h.smooth _ ht.1).continuous).aestronglyMeasurable)
    (integrable h p hy q) (p.continuous.aestronglyMeasurable.mul (measurable_slope h hy))
    (Eventually.of_forall fun x t ht => by
      rw [norm_mul,norm_mul,norm_neg,norm_I,one_mul,mul_assoc,mul_comm (weight _ _) B]
      exact mul_le_mul_of_nonneg_left (ht.2 x) (norm_nonneg _))
    ((dominated p d).mul_const B)
    (Eventually.of_forall fun x t ht => (h.transport t ht.1 x).const_mul _)
  have i : Integrable (fun x => p x * tangent v F y x) := by
    convert a.1.const_mul I using 1
    ext x
    change _ = I * (p x * (-I * tangent v F y x))
    rw [mul_left_comm I (p x),← mul_assoc I,mul_neg,I_mul_I,neg_neg,one_mul]
  have j (x) : testDerivative v p x = fderiv ℝ p x v :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv v p x
  have l := integrable h (testDerivative v p) hy q
  simp_rw [j] at l
  have w := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable l i (integrable h p hy q)
    (fun x _ => p.differentiable x) (fun x _ => h.smooth _ hy x)
  have r : (∫ x, p x * (-I*tangent v F y x)) = I * pairing F (testDerivative v p) y := by
    simp_rw [mul_left_comm (p _) (-I),pairing,j,tangent]
    rw [integral_const_mul,w,neg_mul_neg]
  rw [r] at a
  exact a.2

/-- Joint testing against Schwartz functions gives a tempered boundary distribution. -/
theorem boundary (h : Family F v d) :
    ∃ L : 𝓢(E,ℂ) →L[ℂ] ℂ, ∀ p : 𝓢(E,ℂ),
      Tendsto (fun y => ∫ x, p x * F y x) (𝓝[>] 0) (𝓝 (L p)) := by
  refine WeakEdge.distribution (testDerivative v).continuous (map_zero _) (derivative h)
    (control h) ?_ ?_
  · intro p q y hy k
    simp only [add_apply,add_mul]
    exact integral_add (integrable h p hy k) (integrable h q hy k)
  · intro a p y hy k
    simp only [smul_apply,smul_mul_assoc,integral_smul]

end
end FromAxioms.SchwartzEdge
