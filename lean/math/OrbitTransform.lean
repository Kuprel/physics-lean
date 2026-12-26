import math.LittleFiber

/-!
# From abstract states to wavefunctions

Evaluate a regular packet after moving its momentum to the reference
point. Invariance under the stabilizer makes its norm the intrinsic
density on the shell. Restricting the resulting wave to a measurable
region preserves all inner products of the corresponding spectral
projections.
-/

namespace Theory.OrbitTransform
open MeasureTheory Filter SpinFrame SpinPoincare Wigner FrameChange
open HaarOrbit SharpMass ShellDensity OrbitValue LittleFiber FiberForm
open MomentumProjection BorelFrames Theory.RegularSpace
open scoped ENNReal
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} {O : Orbit h}
  {k : Shell O.mass} (L : Section k)

abbrev Waves := Lp (Fiber L) 2 O.measure

def ev (g : Spinor) := (evaluate L).comp (act O g⁻¹)
def wave (x : space O) (p : Shell O.mass) := ev L (L.frame p) x

theorem cont (x : space O) : Continuous (fun A => ev L A x) :=
  (continuous_vector L x).comp continuous_inv

theorem borel (x : space O) : StronglyMeasurable (wave L x) :=
  (cont L x).stronglyMeasurable.comp_measurable L.borel

include L in
omit [CompleteSpace H] in
theorem descend {Q : Shell O.mass → Prop} (mq : MeasurableSet {p | Q p})
    (a : ∀ᵐ g ∂haar, Q (g • k)) : ∀ᵐ p ∂O.measure, Q p := by
  obtain ⟨s,ms,e⟩ := mq
  have m : ∀ p : Shell O.mass, p.momentum ∈ s ↔ Q p :=
    fun p => Set.ext_iff.mp e p
  have d : ∀ᵐ z ∂O.ρ, z ∈ s := (pull O L ms).mpr (a.mono fun g hg => (m _).mpr hg)
  exact ((ae_map_iff continuous_momentum.measurable.aemeasurable ms).mp d).mono
    fun p hp => (m p).mp hp

theorem at_norm (x : space O) (A : Spinor) : (RCLike.ofReal ‖ev L A x‖:ℂ)^2 = D L x A := by
  have e := norm_at L A⁻¹ x
  rw [inv_inv] at e
  exact e

theorem pointwise (x y : space O) (A : Spinor) :
    inner ℂ (ev L A x) (ev L A y) = B L x y A := by
  rw [inner_eq_sum_norm_sq_div_four,← map_add,← map_sub,← map_smul,← map_sub,
    ← map_add,at_norm,at_norm,at_norm,at_norm,div_eq_mul_inv]
  rfl

theorem at_frame (x y : space O) (g : Spinor) :
    inner ℂ (wave L x (g • k)) (wave L y (g • k)) = B L x y g := by
  have d (z : space O) : D L z (L.frame (g • k)) = D L z g :=
    congrArg Complex.ofReal (independent O L z.property _ _ (L.sends _))
  rw [wave,wave,pointwise]
  simp only [B,d]

theorem integrable_pair (x y : space O) :
    Integrable (fun p => inner ℂ (wave L x p) (wave L y p)) O.measure ∧
    ∀ s (hs : MeasurableSet s),
      ∫ p in Shell.momentum ⁻¹' s, inner ℂ (wave L x p) (wave L y p) ∂O.measure =
        inner ℂ (projected x s hs) (projected y s hs) := by
  obtain ⟨_,f,m,i,e,t⟩ := local_inner L x y
  have u : (fun p => inner ℂ (wave L x p) (wave L y p)) =ᵐ[O.measure] f ∘ Shell.momentum := by
    apply descend L (measurableSet_eq_fun ((borel L x).inner (borel L y)).measurable
      (m.comp continuous_momentum.measurable))
    filter_upwards [e] with g hg
    exact (at_frame L x y g).trans hg
  exact ⟨((integrable_map_measure i.aestronglyMeasurable
    continuous_momentum.measurable.aemeasurable).mp i).congr u.symm,fun s hs =>
    (integral_congr_ae (ae_restrict_of_ae u)).trans
      ((setIntegral_map hs i.aestronglyMeasurable
        continuous_momentum.measurable.aemeasurable).symm.trans (t s hs))⟩

theorem square_integrable (x : space O) : MemLp (wave L x) 2 O.measure := by
  rw [memLp_two_iff_integrable_sq_norm (borel L x).aestronglyMeasurable]
  have i := (integrable_pair L x x).1.norm
  simpa only [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] using i

abbrev Index (O : Orbit h) := {s : Set Four // MeasurableSet s} × space O

def original (i : Index O) := projected i.2 i.1.val i.1.property

def modelVector (i : Index O) : Waves L :=
  ((square_integrable L i.2).indicator (continuous_momentum.measurable i.1.property).nullMeasurableSet).toLp _

theorem sample (i : Index O) : ⇑(modelVector L i) =ᵐ[O.measure]
    (Shell.momentum ⁻¹' i.1.val).indicator (wave L i.2) :=
  MemLp.coeFn_toLp _

theorem gram (i j : Index O) :
    inner ℂ (original i) (original j) = inner ℂ (modelVector L i) (modelVector L j) := by
  obtain ⟨⟨s,hs⟩,x⟩ := i
  obtain ⟨⟨t,ht⟩,y⟩ := j
  have sym {s : Set Four} (hs : MeasurableSet s) (v w : H) :
      inner ℂ (P (data h) hs v) w = inner ℂ v (P (data h) hs w) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (self_adjoint (data h) hs)) v w
  have m := hs.inter ht
  change inner ℂ (P (data h) hs x.val) (P (data h) ht y.val) = _
  have v := (integrable_pair L x y).2 _ m
  unfold projected at v
  rw [sym,intersection,← projection (data h) m y.val,← sym m,
    ← v,← integral_indicator (continuous_momentum.measurable m),
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sample L (⟨s,hs⟩,x),sample L (⟨t,ht⟩,y)] with p a b
  rw [a,b]
  by_cases u : p.momentum ∈ s <;> by_cases v : p.momentum ∈ t <;>
    simp [Set.indicator, u,v]

end
end Theory.OrbitTransform
