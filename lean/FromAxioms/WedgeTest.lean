import FromAxioms.WedgeWave

/-!
# Local smearings of the free scalar

All smooth real functions compactly supported in the open wedge are
allowed. Their null derivatives have the same locality. Integration by
parts will control the large momenta through the whole complex boost.
-/

namespace FromAxioms.WedgeTest
noncomputable section
open ModularStrip WedgeWave Complex MeasureTheory Set
open scoped Real ComplexConjugate ContDiff

def tests : Submodule ℝ (X → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ wedge}
  zero_mem' := by
    exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,
    (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' c f hf := ⟨contDiff_const.smul hf.1,hf.2.1.smul_left,
    (tsupport_comp_subset (g := fun x : ℝ => c • x) (smul_zero _) f).trans hf.2.2⟩

abbrev Test := ↥tests

variable (f : Test)

theorem smooth : ContDiff ℝ ∞ f.val := f.property.1
theorem compact : HasCompactSupport f.val := f.property.2.1
theorem localize : tsupport f.val ⊆ wedge := f.property.2.2

def diff (v : X) : Test :=
  ⟨fun x => fderiv ℝ f.val x v,
    ((smooth f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    ((compact f).fderiv ℝ).comp_left (g := fun L : X →L[ℝ] ℝ => L v) rfl,
    (tsupport_comp_subset (g := fun L : X →L[ℝ] ℝ => L v) rfl _).trans
      ((tsupport_fderiv_subset ℝ).trans (localize f))⟩

def packet (p : X) (z : ℂ) : ℂ := ∫ x, f.val x • wave p z x
def size : ℝ := ∫ x, ‖f.val x‖

theorem size_nonneg : 0 ≤ size f := integral_nonneg fun _ => norm_nonneg _

theorem test_integrable {g : X → ℂ} (hg : Continuous g) :
    Integrable (fun x => f.val x • g x) :=
  ((smooth f).continuous.smul hg).integrable_of_hasCompactSupport (compact f).smul_right

theorem packet_cont : Continuous (Function.uncurry (packet f)) := by
  let F := fun q : X × ℂ => fun x : X => f.val x • wave q.1 q.2 x
  have c : Continuous (Function.uncurry F) :=
    ((smooth f).continuous.comp continuous_snd).smul WedgeWave.cont
  have e (q : X × ℂ) : (∫ x in tsupport f.val, F q x) = packet f q.1 q.2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [F,image_eq_zero_of_notMem_tsupport hx]
  exact (continuous_parametric_integral_of_continuous (μ := volume) c (compact f)).congr e

theorem packet_bound {p : X} (hp : p ∈ cone) {z : ℂ} (hz : z ∈ strip) (x : X) :
    ‖f.val x • wave p z x‖ ≤ ‖f.val x‖ := by
  by_cases h : x ∈ tsupport f.val
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bound hp (localize f h) hz)
  simp [image_eq_zero_of_notMem_tsupport h]

theorem size_int : Integrable (fun x => ‖f.val x‖) :=
  ((smooth f).continuous.integrable_of_hasCompactSupport (compact f)).norm

theorem estimate {p : X} (hp : p ∈ cone) {z : ℂ} (hz : z ∈ strip) :
    ‖packet f p z‖ ≤ size f :=
  norm_integral_le_of_norm_le (size_int f) (ae_of_all _ (packet_bound f hp hz))

theorem regular {p : X} (hp : p ∈ cone) : Regular (packet f p) := by
  have h : Continuous (fun r : X × ℂ => ((p,r.2),r.1)) := by fun_prop
  have hc := WedgeWave.cont.comp h
  change Continuous (fun r : X × ℂ => wave p r.2 r.1) at hc
  have hfs : Continuous (fun r : X × ℂ => f.val r.1) := (smooth f).continuous.comp continuous_fst
  refine StripIntegral.regular (F := fun x z => f.val x • wave p z x)
    (hfs.smul hc) ?_ (size_int f) (ae_of_all _ fun x z hz => packet_bound f hp hz x)
  exact ae_of_all _ fun x => ((analytic p x).const_smul (f.val x)).differentiableOn

theorem turn (p : X) (t : ℝ) :
    packet f p (1 + edge t) = conj (packet f (transverse p) (edge t)) := by
  simp only [packet, WedgeWave.flip, ← integral_conj, real_smul, map_mul, conj_ofReal]

theorem real_packet (p : X) (t : ℝ) :
    packet f p (edge t) = packet f (boost (-π*t) p) 0 := by
  simp only [packet, real_wave]

theorem ibp (v p : X) (z : ℂ) :
    packet f p z * phase p z v = -packet (diff f v) p z := by
  have dg (x : X) : fderiv ℝ (wave p z) x v = wave p z x * phase p z v :=
    DFunLike.congr_fun (gradient p x z).fderiv v
  have cw : Continuous (wave p z) := (show Differentiable ℝ (wave p z)
    from fun x => (gradient p x z).differentiableAt).continuous
  let : Measure.IsAddHaarMeasure (volume : Measure X) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (ℝ × ℝ)) volume
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (v := v) (f := f.val) (g := wave p z)
    (test_integrable (diff f v) cw)
    (test_integrable f (by simp_rw [dg]; exact cw.mul continuous_const))
    (test_integrable f cw) (fun x _ => (smooth f).differentiable (by simp) x)
    (fun x _ => (gradient p x z).differentiableAt)
  rw [packet,← integral_mul_const]
  simp_rw [dg, smul_mul_assoc] at *
  exact h

end
end FromAxioms.WedgeTest
