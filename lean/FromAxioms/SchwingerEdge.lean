import FromAxioms.SchwingerSignal

/-!
# Tempered boundary values for the relative spacetime displacement

Test time and space together. The bound on the matrix elements is
uniform down to the real axis and requires no minimum support width.
A compact smooth test detects the connected distribution in any
open real-time interval, arbitrarily close to zero spatial translation.
-/
namespace FromAxioms.SchwingerEdge
open Filter Topology MeasureTheory
open BulkDistribution (Plane)
open SmearFourth (Weak)
open SchwingerSpace (space flow)
open SchwingerClock (time)
open SchwingerSpatial (momentumFlow)
open SchwingerSignal (left subtracted)
open scoped SchwartzMap InnerProductSpace ContDiff
noncomputable section

abbrev Test := 𝓢(Plane,ℂ)
abbrev Distribution := Test →L[ℂ] ℂ

theorem test {f : Plane → ℂ} (c : Continuous f) {B : ℝ} (h : ∀ a, ‖f a‖ ≤ B) :
    ∃ L : Distribution, ∀ p : Test, L p = ∫ a, p a * f a := by
  have i (p : Test) : Integrable (fun a => p a * f a) := by
    refine (p.integrable.norm.mul_const B).mono (p.continuous.mul c).aestronglyMeasurable ?_
    filter_upwards with a
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)).trans (Real.le_norm_self _)
  let L : Test →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∫ a, p a * f a
      map_add' := by
        intro p q
        simp only [add_apply,add_mul]
        exact integral_add (i p) (i q)
      map_smul' := by
        intro r p
        simp only [smul_apply,smul_mul_assoc,integral_smul,RingHom.id_apply] }
  obtain ⟨A,d,z,b⟩ := SchwartzEdge.majorant (E := Plane) 0
  have e : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt,map_zero]
    have m := (d.tendsto 0).mul_const B
    rw [z,zero_mul] at m
    refine squeeze_zero_norm (fun p => ?_) m
    refine (norm_integral_le_integral_norm _).trans ?_
    have q : 0 ≤ B := (norm_nonneg _).trans (h 0)
    apply le_trans _ (mul_le_mul_of_nonneg_right (b p) q)
    rw [← integral_mul_const]
    refine integral_mono (i p).norm ((SchwartzEdge.dominated p 0).mul_const B) (fun a => ?_)
    rw [norm_mul]
    exact mul_le_mul (le_mul_of_one_le_right (norm_nonneg _) (by simp [SchwartzEdge.weight]))
      (h a) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (SchwartzEdge.wp _ _))
  exact ⟨⟨L,e⟩,fun _ => rfl⟩

theorem local_test {f : Plane → ℂ} (c : Continuous f)
    {L : Distribution} (e : ∀ p : Test, L p = ∫ a, p a * f a)
    {U : Set Plane} (o : IsOpen U) {x : Plane} (u : x ∈ U) (h : f x ≠ 0) :
    ∃ p : Test, HasCompactSupport ⇑p ∧ tsupport ⇑p ⊆ U ∧ L p ≠ 0 := by
  by_contra! bad
  have a : ∀ᵐ y ∂volume, y ∈ U → f y = 0 := by
    refine o.ae_eq_zero_of_integral_contDiff_smul_eq_zero (c.locallyIntegrable.locallyIntegrableOn U) ?_
    intro g d k w
    have r := k.comp_left Complex.ofReal_zero
    let p : Test := r.toSchwartzMap (Complex.ofRealCLM.contDiff.comp d)
    have s : tsupport ⇑p ⊆ U := by
      apply Set.Subset.trans _ w
      apply closure_mono
      intro y hy
      exact fun q => hy (by change (g y : ℂ) = 0; rw [q,Complex.ofReal_zero])
    have m := bad p r s
    rw [e] at m
    simp only [Complex.real_smul]
    exact m
  have m := (o.inter (isOpen_ne_fun c (continuous_const (y := (0:ℂ))))).measure_pos volume
    ⟨x,u,h⟩
  have zero : volume {y | ¬(y ∈ U → f y = 0)} = 0 := ae_iff.mp a
  refine m.ne' (measure_mono_null ?_ zero)
  intro y v b
  exact v.2 (b v.1)

section Limit
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem dominated (U : Plane → E ≃ₗᵢ[ℂ] E) (c : ∀ y, Continuous (fun a => U a y))
    (F : HeatGenerator.Flow E) (h : ∀ s, 0 ≤ s → ∀ y, ‖F.T s y‖ ≤ ‖y‖)
    (x y : E) (p : Test) :
    Tendsto (fun s => ∫ a, p a * ⟪x,U a (F.T s y)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (∫ a, p a * ⟪x,U a y⟫_ℂ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖p a‖ * (‖x‖ * ‖y‖))
    (Eventually.of_forall fun s => (p.continuous.mul
      (continuous_const.inner (c (F.T s y)))).aestronglyMeasurable) ?_
    (p.integrable.norm.mul_const _) (Eventually.of_forall fun a => ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with a
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (h s (show 0 < s from hs).le y) (norm_nonneg _)
  · have e : Continuous (fun s => p a * ⟪x,U a (F.T s y)⟫_ℂ) :=
      continuous_const.mul (continuous_const.inner ((U a).continuous.comp (F.strong y)))
    simpa only [F.zero] using (e.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

theorem exists_test (U : Plane → E ≃ₗᵢ[ℂ] E) (c : ∀ y, Continuous (fun a => U a y)) (x y : E) :
    ∃ L : Distribution, ∀ p : Test, L p = ∫ a, p a * ⟪x,U a y⟫_ℂ := by
  refine test (continuous_const.inner (c y)) (B := ‖x‖ * ‖y‖) fun a => ?_
  exact (norm_inner_le_norm _ _).trans_eq (congrArg (‖x‖ * ·) ((U a).norm_map y))

end Limit

variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)
local notation "U" => SchwingerSpatial.translate ht hs

def functional (x y : space ht hs) : Distribution :=
  (exists_test U (SchwingerSpatial.strong ht hs) x y).choose

theorem evaluate (x y : space ht hs) (p : Test) :
    functional ht hs x y p = ∫ a, p a * ⟪x,U a y⟫_ℂ :=
  (exists_test U (SchwingerSpatial.strong ht hs) x y).choose_spec p

theorem boundary (x y : space ht hs) (p : Test) :
    Tendsto (fun s : ℝ => ∫ a : Plane, p a *
      SchwingerClock.W ht hs x ((momentumFlow ht hs).U a.2 y) ((a.1:ℂ) - s*Complex.I))
      (𝓝[>] 0) (𝓝 (functional ht hs x y p)) := by
  rw [evaluate]
  refine (dominated U (SchwingerSpatial.strong ht hs) (flow ht hs)
    (SchwingerSpace.contraction ht hs) x y p).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  refine integral_congr_ae (Eventually.of_forall fun a => congrArg (p a * ·) ?_)
  exact ((SchwingerSignal.along (flow ht hs) (time ht hs) x
    ((momentumFlow ht hs).U a.2 y) a.1 s).trans
    (congrArg (fun v => ⟪x,(time ht hs).U a.1 v⟫_ℂ)
      (SchwingerSpatial.heat_commutes ht hs a.2 (show 0 < s from hs').le y))).symm

def connected (b : SchwingerBoxes.Split) (c : ℝ) :=
  functional ht hs (left ht hs b) ((flow ht hs).T c (subtracted ht hs b))

/-- There is a single depth for which every time interval and every
neighborhood of the spatial origin admit a detecting compact test. -/
def Detected (b : SchwingerBoxes.Split) :=
  ∃ c : ℝ, 0 < c ∧ SchwingerDefect.connected ht (SchwingerSignal.moved b (c,0)) < 0 ∧
    ∀ u v : ℝ, u < v → ∀ δ : ℝ, 0 < δ → ∃ p : Test, HasCompactSupport ⇑p ∧
      tsupport ⇑p ⊆ Set.Ioo u v ×ˢ Set.Ioo (-δ) δ ∧ connected ht hs b c p ≠ 0

theorem detected {b : SchwingerBoxes.Split} (s : SchwingerSignal.Signal ht hs b) :
    Detected ht hs b := by
  obtain ⟨c,h,g,a⟩ := s.persists
  refine ⟨c,h,g,fun u v q δ d => ?_⟩
  obtain ⟨w,i,n⟩ := a u v q
  let y := (flow ht hs).T c (subtracted ht hs b)
  have e : Continuous (fun z => ⟪left ht hs b,SchwingerSpatial.translate ht hs z y⟫_ℂ) :=
    continuous_const.inner (SchwingerSpatial.strong ht hs y)
  exact local_test e (evaluate ht hs (left ht hs b) y) (isOpen_Ioo.prod isOpen_Ioo)
    (x := (w,0)) ⟨i,neg_lt_zero.mpr d,d⟩ n

end
end FromAxioms.SchwingerEdge
