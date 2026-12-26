import math.EventFiniteCorrection

/-!
# Blind directions for finite integral data

An interval and its continuous kernel define one reading.
Uniformly bounded functions vanishing eventually away from
one radius become invisible to any fixed finite list.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open MeasureTheory intervalIntegral

structure Kernel where
  a : ℝ
  b : ℝ
  w : ℝ → ℝ
  order : a ≤ b
  cont : ContinuousOn w (Icc a b)

namespace Kernel

variable {R : ℝ} (k : Kernel)

theorem regular (f : jets R) :
    ContinuousOn (fun r => k.w r*(f.val r).1) (Icc k.a k.b) :=
  k.cont.mul f.property.1.fst.continuousOn

def read (R : ℝ) : jets R →ₗ[ℝ] ℝ where
  toFun f := ∫ r in k.a..k.b, k.w r*(f.val r).1
  map_add' f g := by
    change (∫ r in k.a..k.b, k.w r*((f.val r).1+(g.val r).1)) = _
    simp only [mul_add]
    exact integral_add ((k.regular f).intervalIntegrable_of_Icc k.order)
      ((k.regular g).intervalIntegrable_of_Icc k.order)
  map_smul' t f := by
    change (∫ r in k.a..k.b, k.w r*(t*(f.val r).1)) =
      t*(∫ r in k.a..k.b, k.w r*(f.val r).1)
    rw [← intervalIntegral.integral_const_mul]
    simp only [mul_left_comm t]

theorem fades {u : ℕ → jets R} {M : ℝ}
    (b : ∀ n r, |((u n).val r).1| ≤ M)
    (z : ∀ r ≠ R, Tendsto (fun n => ((u n).val r).1) atTop (𝓝 0)) :
    Tendsto (fun n => k.read R (u n)) atTop (𝓝 0) := by
  let p := volume.restrict (Ioc k.a k.b)
  have t (n : ℕ) : Integrable (fun r => k.w r*((u n).val r).1) p :=
    ((k.regular (u n)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have m : Integrable k.w p := k.cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have d : Tendsto (fun n => ∫ r, k.w r*((u n).val r).1 ∂p) atTop
      (𝓝 (∫ _r, (0:ℝ) ∂p)) := by
    refine tendsto_integral_of_dominated_convergence (fun r => ‖k.w r‖*M)
      (fun n => (t n).aestronglyMeasurable) (m.norm.mul_const M) (fun n => ?_) ?_
    · exact Eventually.of_forall fun r => by
        rw [norm_mul,Real.norm_eq_abs ((u n).val r).1]
        exact mul_le_mul_of_nonneg_left (b n r) (norm_nonneg _)
    filter_upwards [p.ae_ne R] with r h
    simpa only [mul_zero] using (z r h).const_mul (k.w r)
  rw [MeasureTheory.integral_zero] at d
  simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,intervalIntegral.integral_of_le k.order]
    using d

end Kernel

variable {ι : Type*} {R : ℝ}

variable {κ : Type*}

def extras (R : ℝ) (s : κ → ℝ) : jets R →ₗ[ℝ] (κ → ℝ × ℝ) where
  toFun f i := f.val (s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def samples (R : ℝ) (k : ι → Kernel) (s : κ → ℝ) :
    jets R →ₗ[ℝ] ((ι → ℝ) × (ℝ × ℝ)) × (κ → ℝ × ℝ) :=
  ((LinearMap.pi fun i => (k i).read R).prod (atCenter R)).prod (extras R s)

theorem vanish [Fintype ι] [Fintype κ] (k : ι → Kernel) (s : κ → ℝ)
    {u : ℕ → jets R} {M : ℝ} {y : ℝ × ℝ}
    (b : ∀ n r, |((u n).val r).1| ≤ M)
    (z : ∀ r ≠ R, Tendsto (fun n => (u n).val r) atTop (𝓝 0))
    (v : ∀ n, (u n).val R = y) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ n in atTop, ∃ (f : jets R), (∀ i, (k i).read R f = 0) ∧ f.val R = y ∧
      (∀ i, s i ≠ R → f.val (s i) = 0) ∧
      ∀ r, |((u n).val r).1-(f.val r).1| < δ ∧ |((u n).val r).2-(f.val r).2| < δ := by
  classical
  let out (i : κ) := if s i = R then y else (0 : ℝ × ℝ)
  have t : Tendsto (fun n => samples R k s (u n)) atTop (𝓝 ((0,y),out)) := by
    apply Tendsto.prodMk_nhds
    · apply Tendsto.prodMk_nhds
      · exact tendsto_pi_nhds.mpr fun i => (k i).fades b (fun r h =>
          (z r h).fst_nhds)
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (v n).symm)
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun n => (u n).val (s i)) atTop (𝓝 (out i))
    simp only [out]
    by_cases h : s i = R
    · rw [ite_eq_left h,h]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (v n).symm)
    rw [ite_eq_right h]
    exact z _ h
  obtain ⟨c,a,h⟩ := correction _ (onWindow R) t
  filter_upwards [h.norm.eventually_lt_const
    (by simpa using d : ‖(0 : C(window R,ℝ × ℝ))‖ < δ)] with n g
  refine ⟨u n - c n,fun i => congrFun (congrArg Prod.fst (congrArg Prod.fst (a n))) i,
    congrArg Prod.snd (congrArg Prod.fst (a n)),fun i x => ?_,fun r => ?_⟩
  · exact (congrFun (congrArg Prod.snd (a n)) i).trans (ite_eq_right x)
  change |((u n).val r).1-(((u n).val r).1-((c n).val r).1)| < δ ∧
    |((u n).val r).2-(((u n).val r).2-((c n).val r).2)| < δ
  rw [sub_sub_cancel,sub_sub_cancel]
  exact ⟨(control (c n) r).1.trans_lt g,(control (c n) r).2.trans_lt g⟩

end
end Theory.EventGeometry.Spherical.Radial.Perturb
