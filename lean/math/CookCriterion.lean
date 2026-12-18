import math.StrongIsometryLimit
import math.SchrodingerStationary

/-!
# Cook's criterion for bounded perturbations

For the perturbed group G, the derivative of G(−t) F(t) x exists on the
whole Hilbert space. Apply the interaction-picture identity with the roles
of the free and perturbed groups exchanged.
-/
namespace Theory.SchrodingerMath.Cook
open Complex Stone Interaction Filter MeasureTheory Set
open scoped Topology InnerProductSpace
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F G : Flow E) {B : E →L[ℂ] E}

def compare (t : ℝ) : E ≃ₗᵢ[ℂ] E := (F.U t).trans (G.U (-t))

def WaveOperator (L : Filter ℝ) (W : E →ₗᵢ[ℂ] E) : Prop :=
  ∀ x, Tendsto (fun t => G.U (-t) (F.U t x)) L (𝓝 (W x))

omit [CompleteSpace E] in
private theorem minus_bound (hb : B.toLinearMap.IsSymmetric)
    (A : E →ₗ.[ℂ] E) (ha : A = addBounded (generator F) B) (x : E) :
    Tested (fun z : A.domain => z.val) (fun z => A z) (fun _ => -B) (fun t => F.U t x) := by
  subst A
  refine ⟨F.strong x,?_⟩
  intro z t
  change HasDerivAt (fun s => ⟪z.val,F.U s x⟫_ℂ)
    (-I * (⟪generator F z + B z.val,F.U t x⟫_ℂ + ⟪z.val,-B (F.U t x)⟫_ℂ)) t
  have hs : ⟪B z.val,F.U t x⟫_ℂ = ⟪z.val,B (F.U t x)⟫_ℂ := hb _ _
  rw [inner_add_left,hs,inner_neg_right,add_neg_cancel_right]
  exact (weak_orbit F x).scalar z t

theorem derivative (hb : B.toLinearMap.IsSymmetric) (hg : generator G = addBounded (generator F) B)
    (x : E) (t : ℝ) :
    HasDerivAt (fun u => compare F G u x) (I • G.U (-t) (B (F.U t x))) t := by
  have hv : Series.Regular (fun _ : ℝ => -B) := fun _ => continuous_const
  have h := to_picture G (domain_tests G) hv (minus_bound F hb _ hg x) t
  rw [rotate_apply,pull,← G.add,add_neg_cancel,G.zero,show (-B) (F.U t x) = -B (F.U t x) from rfl,
    map_neg,smul_neg,neg_smul,neg_neg] at h
  exact h

theorem integrable_derivative (x : E) (h : Integrable (fun t => ‖B (F.U t x)‖)) :
    Integrable (fun t => I • G.U (-t) (B (F.U t x))) := by
  have c := pull_cont G (B.continuous.comp (F.strong x))
  have a : Continuous (fun t => I • G.U (-t) (B (F.U t x))) := continuous_const.smul c
  refine h.mono' a.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul,Complex.norm_I,one_mul,LinearIsometryEquiv.norm_map]

theorem limits (hb : B.toLinearMap.IsSymmetric) (hg : generator G = addBounded (generator F) B)
    (x : E) (h : Integrable (fun t => ‖B (F.U t x)‖)) :
    (∃ y : E, Tendsto (fun t => compare F G t x) atTop (𝓝 y)) ∧
    (∃ y : E, Tendsto (fun t => compare F G t x) atBot (𝓝 y)) := by
  have hi := integrable_derivative F G x h
  have hd := derivative F G hb hg x
  exact ⟨⟨_,tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun t _ => hd t)
    hi.integrableOn⟩,⟨_,tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun t _ => hd t) hi.integrableOn⟩⟩

theorem criterion (hb : B.toLinearMap.IsSymmetric) (hg : generator G = addBounded (generator F) B)
    (a : ι → E) (ha : CyclicIsometry.Total a)
    (hi : ∀ i, Integrable (fun t => ‖B (F.U t (a i))‖)) :
    ∃ Wp Wm : E →ₗᵢ[ℂ] E, WaveOperator F G atTop Wp ∧ WaveOperator F G atBot Wm := by
  have h (i) := limits F G hb hg (a i) (hi i)
  obtain ⟨Wp,hp⟩ := StrongIsometryLimit.exists_limit atTop (compare F G) a ha (fun i => (h i).1)
  obtain ⟨Wm,hm⟩ := StrongIsometryLimit.exists_limit atBot (compare F G) a ha (fun i => (h i).2)
  exact ⟨Wp,Wm,hp,hm⟩

omit [CompleteSpace E] in
theorem intertwines {L : Filter ℝ} [L.NeBot] {W : E →ₗᵢ[ℂ] E}
    (h : WaveOperator F G L W) {s : ℝ} (hs : Tendsto (fun t => t+s) L L) (x : E) :
    W (F.U s x) = G.U s (W x) := by
  have u := ((G.U s).continuous.tendsto _).comp ((h x).comp hs)
  apply tendsto_nhds_unique (h (F.U s x))
  refine u.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,← G.add,show s + -(t+s) = -t by ring,F.add]

omit [CompleteSpace E] in
/-- A cofinal change of the time parameter preserves a scattering limit.
If the clock has a cofinal right inverse, the two formulations are equivalent. -/
theorem clock_iff {L : Filter ℝ} {W : E →ₗᵢ[ℂ] E} {f g : ℝ → ℝ}
    (hf : Tendsto f L L) (hg : Tendsto g L L) (right : Function.RightInverse g f) :
    WaveOperator F G L W ↔
      ∀ x, Tendsto (fun t => G.U (-(f t)) (F.U (f t) x)) L (𝓝 (W x)) := by
  refine ⟨fun h x => (h x).comp hf,fun h x => ?_⟩
  simpa only [Function.comp_def,right _] using (h x).comp hg

end
end Theory.SchrodingerMath.Cook
