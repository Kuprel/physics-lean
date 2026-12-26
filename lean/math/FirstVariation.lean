import Mathlib
import math.Irreducible

/-!
# Compactly supported variations of a field action

Integrate the *difference* in action, so the unperturbed action may be
infinite. Only the variation needs compact support. Compactness also
supplies the domination needed to differentiate through the integral.
-/

namespace Theory.FieldAction
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff

abbrev X (n : ℕ) := Fin n → ℝ
abbrev Jet (n : ℕ) (V : Type*) := V × (Fin n → V)
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def axis (i : Fin n) : X n := Pi.single i 1
def jet (u : X n → V) (x : X n) : Jet n V :=
  (u x, fun i => fderiv ℝ u x (axis i))

theorem smooth_jet {u : X n → V} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (jet u) := by
  exact hu.prodMk (contDiff_pi.mpr fun _ =>
    (hu.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const)

theorem jet_compact {w : X n → V} (hw : HasCompactSupport w) : HasCompactSupport (jet w) := by
  apply HasCompactSupport.intro (K := tsupport w) hw
  intro x hx
  have h : w x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [jet, h, fderiv_of_notMem_tsupport ℝ hx, Pi.zero_def]

variable (L : Jet n V → ℝ) (u w : X n → V)

def changeInAction (t : ℝ) :=
  ∫ x, L (jet (u + t • w) x) - L (jet u x)

def variation (x : X n) := fderiv ℝ L (jet u x) (jet w x)

theorem first_variation (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w) :
    HasDerivAt (changeInAction L u w) (∫ x, variation L u w x) 0 := by
  let F (t : ℝ) (x : X n) := L (jet u x + t • jet w x) - L (jet u x)
  let G (t : ℝ) (x : X n) := fderiv ℝ L (jet u x + t • jet w x) (jet w x)
  have hF (t : ℝ) : Continuous (F t) := by
    exact (hL.continuous.comp ((smooth_jet hu).continuous.add
      ((smooth_jet hw).continuous.const_smul t))).sub
      (hL.continuous.comp (smooth_jet hu).continuous)
  have hG : Continuous (fun z : ℝ × X n => G z.1 z.2) := by
    exact ((hL.continuous_fderiv (by simp)).comp
      (((smooth_jet hu).continuous.comp continuous_snd).add
        (continuous_fst.smul ((smooth_jet hw).continuous.comp continuous_snd)))).clm_apply
      ((smooth_jet hw).continuous.comp continuous_snd)
  let K := tsupport (jet w)
  have hK : IsCompact K := jet_compact hk
  obtain ⟨M, hm⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod hK).exists_bound_of_continuousOn
    hG.continuousOn
  have hi : Integrable (K.indicator fun _ => M) (volume : Measure (X n)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hb : ∀ᵐ x ∂(volume : Measure (X n)), ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖G t x‖ ≤ K.indicator (fun _ => M) x := by
    filter_upwards with x t ht
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hm (t, x) ⟨ht, hx⟩
    · rw [indicator_of_notMem hx]
      have hz : jet w x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [G, hz]
  have hder (x : X n) (t : ℝ) : HasDerivAt (fun s => F s x) (G t x) t := by
    have h : HasDerivAt (fun s : ℝ => jet u x + s • jet w x) (jet w x) t := by
      simpa using (((hasDerivAt_id' t).smul_const (jet w x)).const_add (jet u x))
    exact (((hL.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).sub_const _)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (by simp [F]) (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    hb hi (Eventually.of_forall fun x t _ => hder x t)).2
  have he (t : ℝ) : jet (u + t • w) = jet u + t • jet w := by
    funext x
    have hu' := hu.differentiable (by simp) x
    have hw' := hw.differentiable (by simp) x
    unfold jet
    rw [fderiv_add hu' (hw'.const_smul t), fderiv_const_smul hw']
    rfl
  unfold changeInAction
  simp_rw [he]
  simpa only [G, zero_smul, add_zero, variation] using! h

end
end Theory.FieldAction
