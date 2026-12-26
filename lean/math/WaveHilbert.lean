import Mathlib
import math.Irreducible

/-!
# Unitary descent from functions to square-integrable states

A pointwise action whose norms are transported by measure-preserving maps
respects almost-everywhere equality. Joint measurability supplies measurable
representatives and, below, measurable distances along every group orbit.
-/

namespace Theory.WaveHilbert
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

variable {G X V : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] {μ : Measure X}

/-- A group action on functions, with a measurable transport rule for norms. -/
structure Action (G : Type*) [Group G] [MeasurableSpace G] (μ : Measure X)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] where
  U : G →* Module.End ℂ (X → V)
  back : G → X → X
  preserves : ∀ g, MeasurePreserving (back g) μ μ
  length : ∀ g f x, ‖U g f x‖ = ‖f (back g x)‖
  joint : ∀ f, Measurable f → Measurable (fun z : G × X => U z.1 f z.2)

namespace Action
variable (a : Action G μ V)

omit [BorelSpace V] [SecondCountableTopology V] in
theorem respects (g : G) {f h : X → V} (e : f =ᵐ[μ] h) :
    a.U g f =ᵐ[μ] a.U g h := by
  filter_upwards [(a.preserves g).quasiMeasurePreserving.ae_eq_comp e] with x hx
  have v := a.length g (f - h) x
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,show f (a.back g x) = h (a.back g x) from hx,
    sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at v
  exact v

theorem mem (g : G) (f : Lp V 2 μ) : MemLp (a.U g f) 2 μ := by
  have h : Measurable (a.U g f) :=
    (a.joint _ (Lp.stronglyMeasurable f).measurable).comp (measurable_const.prodMk measurable_id)
  exact ((Lp.memLp f).comp_measurePreserving (a.preserves g)).of_le h.aestronglyMeasurable
    (Eventually.of_forall fun x => (a.length g f x).le)

def act (g : G) (f : Lp V 2 μ) : Lp V 2 μ := (a.mem g f).toLp _

theorem apply_ae (g : G) (f : Lp V 2 μ) : ⇑(a.act g f) =ᵐ[μ] a.U g f :=
  (a.mem g f).coeFn_toLp

theorem norm (g : G) (f : Lp V 2 μ) : ‖a.act g f‖ = ‖f‖ := by
  have e : eLpNorm (a.U g f) 2 μ = eLpNorm (⇑f ∘ a.back g) 2 μ :=
    eLpNorm_congr_norm_ae (a.mem g f).aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).comp_measurePreserving (a.preserves g))
      (Eventually.of_forall (a.length g f))
  rw [act,Lp.norm_toLp,e,eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
    (a.preserves g),Lp.norm_def]

def linear (g : G) : Module.End ℂ (Lp V 2 μ) where
  toFun := a.act g
  map_add' f h := by
    apply Lp.ext
    refine (a.apply_ae g _).trans ((a.respects g (Lp.coeFn_add f h)).trans ?_)
    rw [map_add]
    exact ((a.apply_ae g f).add (a.apply_ae g h)).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' c f := by
    apply Lp.ext
    refine (a.apply_ae g _).trans ((a.respects g (Lp.coeFn_smul c f)).trans ?_)
    rw [map_smul]
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c (a.act g f)).symm
    filter_upwards [a.apply_ae g f] with x hx
    exact congrArg (c • ·) hx.symm

theorem one (f : Lp V 2 μ) : a.act 1 f = f := by
  apply Lp.ext
  simpa only [map_one,one_apply_eq_self] using a.apply_ae 1 f

theorem mul (g h : G) (f : Lp V 2 μ) : a.act (g*h) f = a.act g (a.act h f) := by
  apply Lp.ext
  refine (a.apply_ae _ f).trans ?_
  rw [map_mul,mul_apply_eq_comp]
  exact ((a.apply_ae g _).trans (a.respects g (a.apply_ae h _))).symm

/-- Each group element acts by a surjective complex linear isometry. -/
def unitary (g : G) : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ where
  toLinearMap := a.linear g
  invFun := a.act g⁻¹
  left_inv f := by change a.act g⁻¹ (a.act g f) = f; rw [← a.mul,inv_mul_cancel,a.one]
  right_inv f := by change a.act g (a.act g⁻¹ f) = f; rw [← a.mul,mul_inv_cancel,a.one]
  norm_map' := a.norm g

def representation : G →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ) where
  toFun := a.unitary
  map_one' := LinearIsometryEquiv.ext a.one
  map_mul' g h := LinearIsometryEquiv.ext (a.mul g h)

theorem orbit_distance [SFinite μ] (f h : Lp V 2 μ) :
    Measurable (fun g => dist (a.representation g f) h) := by
  let F (g : G) (x : X) := ‖a.U g f x - h x‖ₑ ^ (2 : ℝ≥0∞).toReal
  have mf : Measurable (Function.uncurry F) :=
    ((a.joint _ (Lp.stronglyMeasurable f).measurable).sub
      ((Lp.stronglyMeasurable h).measurable.comp measurable_snd)).eNorm.pow_const _
  have md : Measurable (fun g => ((∫⁻ x, F g x ∂μ) ^ (1 / (2:ℝ≥0∞).toReal)).toReal) :=
    (mf.lintegral_prod_right.pow_const _).ennreal_toReal
  convert md using 1
  funext g
  change dist (a.act g f) h = _
  have e : ⇑(a.act g f) - ⇑h =ᵐ[μ] a.U g f - ⇑h :=
    (a.apply_ae g f).sub (EventuallyEq.refl _ _)
  have m : AEStronglyMeasurable (a.U g f - ⇑h) μ :=
    ((Lp.aestronglyMeasurable (a.act g f)).sub (Lp.aestronglyMeasurable h)).congr e
  rw [Lp.dist_def, eLpNorm_congr_ae e,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) m]
  rfl

end Action

open Topology TopologicalSpace
open scoped Pointwise

section Automatic
variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- A measurable orbit in a separable metric space is continuous if the
group acts isometrically. Cover the inverse orbit by countably many small
balls. One inverse image has positive Haar measure, so its quotients
contain a neighborhood of the identity by Steinhaus' theorem. -/
theorem automatic {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [SecondCountableTopology H] (U : G →* (H ≃ₗᵢ[ℂ] H)) (v : H)
    (d : ∀ w : H, Measurable (fun g => dist (U g v) w)) :
    Continuous fun g => U g v := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let E (i : ℕ) := {x : G | dist (U x⁻¹ v) (denseSeq H i) < ε/2}
  have cover : ⋃ i, E i = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr
      ((denseRange_denseSeq H).exists_dist_lt (U x⁻¹ v) (half_pos hε))
  obtain ⟨i,hi⟩ : ∃ i, 0 < (Measure.haar : Measure G) (E i) := by
    by_contra! h
    have e := measure_iUnion_null (fun i => nonpos_iff_eq_zero.mp (h i))
    rw [cover] at e
    exact (Measure.measure_univ_pos.mpr (NeZero.ne (Measure.haar : Measure G))).ne' e
  have mE : MeasurableSet (E i) :=
    measurableSet_lt ((d _).comp measurable_inv) measurable_const
  have N := Measure.div_mem_nhds_one_of_haar_pos Measure.haar _ mE hi
  have a : Tendsto (fun y => g⁻¹ * y) (𝓝 g) (𝓝 (1:G)) := by
    have t : ContinuousAt (fun y => g⁻¹ * y) g := continuousAt_const.mul continuousAt_id
    simpa only [inv_mul_cancel] using t.tendsto
  filter_upwards [a N] with y hy
  obtain ⟨b,hb,c,hc,e⟩ := Set.mem_div.mp hy
  change b / c = g⁻¹ * y at e
  have eq : b⁻¹ * (g⁻¹ * y) = c⁻¹ := by rw [← e,div_eq_mul_inv,inv_mul_cancel_left]
  have step : dist (U y v) (U g v) = dist (U c⁻¹ v) (U b⁻¹ v) := by
    rw [← (U g⁻¹).isometry.dist_eq,← (U b⁻¹).isometry.dist_eq]
    change dist (U b⁻¹ ((U g⁻¹ * U y) v)) (U b⁻¹ ((U g⁻¹ * U g) v)) = _
    rw [← map_mul,← map_mul,inv_mul_cancel,map_one]
    change dist ((U b⁻¹ * U (g⁻¹ * y)) v) (U b⁻¹ v) = _
    rw [← map_mul,eq]
  rw [step]
  exact lt_of_le_of_lt (dist_triangle_right _ _ (denseSeq H i))
    (by exact (add_lt_add hc hb).trans_eq (add_halves ε))

/-- Strong continuity on the Hilbert space of equivalence classes. -/
theorem Action.strong [SFinite μ] [MeasurableSpace.CountablyGenerated X]
    (a : Action G μ V) (f : Lp V 2 μ) :
    Continuous (fun g => a.representation g f) := by
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact automatic a.representation f (a.orbit_distance f)

end Automatic
end
end Theory.WaveHilbert
