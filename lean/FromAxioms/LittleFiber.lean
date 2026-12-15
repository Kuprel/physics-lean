import FromAxioms.FiberForm
import FromAxioms.GramCompletion

/-!
# A little-group action recovered from the particle

Complete the regular packets with the local inner product at k. The
stabilizer of k acts by isometries, and no frame is chosen in this action.
-/

namespace FromAxioms.LittleFiber
open SpinFrame SpinPoincare Wigner FrameChange HaarOrbit SharpMass
open ShellDensity FiberForm FromAxioms.RegularSpace GramCompletion
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} {O : Orbit h}
  {k : Shell O.mass} (L : Section k)

abbrev model := build (form L)
abbrev Fiber := (model L).F
abbrev evaluate : space O →ₗ[ℂ] Fiber L := (model L).j

theorem energy (x : space O) :
    inner ℂ (evaluate L x) (evaluate L x) = D L x 1 :=
  ((model L).gram x x).trans (congrFun (same L x) 1)

theorem nontrivial : Nontrivial (Fiber L) := by
  obtain ⟨y,hy⟩ := nonzero L
  refine ⟨evaluate L y,0,fun z => hy ?_⟩
  change evaluate L y = 0 at z
  change (form L).inner y y = 0
  rw [← (model L).gram,show (model L).j y = 0 from z,inner_zero_left]

def restricted : Little k →* Module.End ℂ (space O) :=
  (act O).comp (Little k).subtype

theorem induce :
    ∃ V : Little k →* (Fiber L ≃ₗᵢ[ℂ] Fiber L),
    ∀ A x, V A (evaluate L x) = evaluate L (act O A.val x) :=
  GramCompletion.extend (model L) (restricted (k := k))
    (fun a x => invariant L x a)

def rep := (induce L).choose

theorem action (a : Little k) (x : space O) :
    rep L a (evaluate L x) = evaluate L (act O a.val x) :=
  (induce L).choose_spec a x

theorem norm_at (A : Spinor) (x : space O) :
    (‖evaluate L (act O A x)‖ : ℂ)^2 = D L x A⁻¹ := by
  have e := energy L (act O A x)
  rw [inner_self_eq_norm_sq_to_K,transported,mul_one] at e
  exact e

open MeasureTheory Filter Topology RegularPacket OrbitValue MomentumProjection
open scoped ENNReal

theorem bound {c : ℝ} (hc : 0 ≤ c) (x : space O) (b : Controls O x.val c) :
    ‖evaluate L x‖ ≤ c := by
  have r : O.density x.val ≤ᵐ[O.ρ] fun _ => ENNReal.ofReal (c^2) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (show Measurable (O.density x.val) from Measure.measurable_rnDeriv _ _)
    intro s hs fin
    rw [← withDensity_apply _ hs,O.distribution,setLIntegral_const,
      ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
    have p := pow_le_pow_left₀ (norm_nonneg _) (b s hs fin.ne) 2
    rw [sq_norm,mul_pow,Real.sq_sqrt measureReal_nonneg] at p
    exact p
  have m : Measurable (O.density x.val) := Measure.measurable_rnDeriv _ _
  have a := (pull O L (measurableSet_le m (measurable_const (a := ENNReal.ofReal (c^2))))).mp r
  have q : ∀ᵐ g ∂haar, profile O L x.property g ≤ c^2 := by
    filter_upwards [a,profile_ae O L x.property] with g u v
    rw [v]
    have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top u
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at e
  have u : profile O L x.property 1 ≤ c^2 :=
    closure_minimal (Set.Subset.refl _) (isClosed_le (continuous_profile O L x.property)
      continuous_const) (haar.dense_of_ae q 1)
  have z := energy L x
  rw [inner_self_eq_norm_sq_to_K] at z
  have y : (‖evaluate L x‖:ℂ)^2 = (profile O L x.property 1 : ℂ) := z
  rw [← Complex.ofReal_pow,Complex.ofReal_inj] at y
  exact (sq_le_sq₀ (norm_nonneg _) hc).mp (y.trans_le u)

theorem continuous_vector (x : space O) :
    Continuous (fun A : Spinor => evaluate L (act O A x)) := by
  apply continuous_iff_continuousAt.mpr
  intro A
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have e : Tendsto (fun B : Spinor => B*A⁻¹) (𝓝 A) (𝓝 1) := by
    simpa [ContinuousAt] using (continuous_mul_const A⁻¹).continuousAt (x := A)
  filter_upwards [e.eventually ((act O A x).property.2 _ (half_pos he))] with B u
  change Controls O (R U (B*A⁻¹) (R U A x.val) - R U A x.val) _ at u
  rw [RegularPacket.R_mul,inv_mul_cancel_right] at u
  rw [dist_eq_norm,← map_sub]
  exact (bound L (half_pos he).le _ u).trans_lt (half_lt_self he)

theorem strong (v : Fiber L) : Continuous (fun a : Little k => rep L a v) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨x,hx⟩ := (model L).dense.exists_dist_lt v (show 0 < ε/3 by positivity)
  have c : Continuous (fun b : Little k => rep L b (evaluate L x)) := by
    simp_rw [action]
    exact (continuous_vector L x).comp continuous_subtype_val
  filter_upwards [Metric.tendsto_nhds.mp (c.tendsto a) (ε/3) (by positivity)] with b q
  let w := evaluate L x
  calc
    _ ≤ dist (rep L b v) (rep L b w) + dist (rep L b w) (rep L a w) +
        dist (rep L a w) (rep L a v) :=
      (dist_triangle _ (rep L a w) _).trans (add_le_add_left
        (dist_triangle _ (rep L b w) _) _)
    _ < ε := by
      rw [(rep L b).isometry.dist_eq, (rep L a).isometry.dist_eq,dist_comm w v]
      change dist v w < ε/3 at hx
      change dist (rep L b w) (rep L a w) < ε/3 at q
      linarith
end
end FromAxioms.LittleFiber
