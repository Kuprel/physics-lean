import Mathlib
import math.Irreducible

/-!
# Flux through a null cut

In the triangle 0 ≤ t ≤ x ≤ L the null cut is t = x. The remaining
faces are the original time slice and the right end at x = L. The signed
side term accounts for the transverse directions.
-/

namespace Theory.NullSlabFlux
noncomputable section
open MeasureTheory Set

theorem triangle {L : ℝ} (hL : 0 ≤ L) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..x, f (t,x)) =
    ∫ t in (0 : ℝ)..L, ∫ x in t..L, f (t,x) := by
  let μ := volume.restrict (Icc (0 : ℝ) L)
  let F (x t : ℝ) := if t ≤ x then f (t,x) else 0
  have h : Integrable (Function.uncurry F) (μ.prod μ) := by
    have h' : Integrable (fun y : ℝ × ℝ => f (y.2,y.1)) (μ.prod μ) := by
      unfold μ
      rw [Measure.prod_restrict]
      exact (hf.comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    exact h'.indicator (measurableSet_le measurable_snd measurable_fst)
  rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap h).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change (∫ t in (0 : ℝ)..x, f (t,x)) = ∫ t, (Iic x).indicator (fun t => f (t,x)) t ∂μ
    have he : Iic x ∩ Icc 0 L = Icc 0 x := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,a.2.trans hx.2⟩⟩
    rw [intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc,
      integral_indicator measurableSet_Iic]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iic, he]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change (∫ x, (Ici t).indicator (fun x => f (t,x)) x ∂μ) = ∫ x in t..L, f (t,x)
    have he : Ici t ∩ Icc 0 L = Icc t L := by
      ext x
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,ht.1.trans a.1,a.2⟩⟩
    rw [intervalIntegral.integral_of_le ht.2, ← integral_Icc_eq_integral_Ioc,
      integral_indicator measurableSet_Ici]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ici, he]

abbrev Profile := ℝ × ℝ → ℝ

def through (u : Profile) (L : ℝ) := ∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..x, u (t,x)

theorem through_sub (L : ℝ) {u v : Profile} (hu : Continuous u) (hv : Continuous v) :
    through (u-v) L = through u L - through v L := by
  have hc {f : Profile} (h : Continuous f) : Continuous fun x => ∫ t in (0 : ℝ)..x, f (t,x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x t => f (t,x)) (h.comp continuous_swap) continuous_id
  unfold through
  rw [← intervalIntegral.integral_sub ((hc hu).intervalIntegrable _ _) ((hc hv).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  exact intervalIntegral.integral_sub
    ((hu.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    ((hv.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)

def initial (u : Profile) (L : ℝ) := ∫ x in (0 : ℝ)..L, u (0,x)
def cut (u : Profile) (L : ℝ) := ∫ x in (0 : ℝ)..L, u (x,x)
def face (v : Profile) (L : ℝ) := ∫ t in (0 : ℝ)..L, v (t,L)

theorem initial_sub (L : ℝ) {u v : Profile} (hu : Continuous u) (hv : Continuous v) :
    initial (u-v) L = initial u L - initial v L :=
  intervalIntegral.integral_sub
    ((hu.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hv.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

theorem cut_sub (L : ℝ) {u v : Profile} (hu : Continuous u) (hv : Continuous v) :
    cut (u-v) L = cut u L - cut v L :=
  intervalIntegral.integral_sub
    ((hu.comp (continuous_id.prodMk continuous_id)).intervalIntegrable _ _)
    ((hv.comp (continuous_id.prodMk continuous_id)).intervalIntegrable _ _)

theorem time_flux (L : ℝ) {u a : Profile} (hu : Continuous u) (ha : Continuous a)
    (ht : ∀ t x, HasDerivAt (fun s => u (s,x)) (a (t,x)) t) :
    through a L = cut u L - initial u L := by
  unfold through cut initial
  rw [← intervalIntegral.integral_sub (f := fun x => u (x,x)) (g := fun x => u (0,x))
    ((hu.comp (continuous_id.prodMk continuous_id)).intervalIntegrable _ _)
    ((hu.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  exact intervalIntegral.integral_deriv_eq_sub' (fun s => u (s,x))
    (f' := fun s => a (s,x)) (funext fun s => (ht s x).deriv)
    (fun s _ => (ht s x).differentiableAt) (ha.comp (continuous_id.prodMk continuous_const)).continuousOn

theorem space_flux {L : ℝ} (hL : 0 ≤ L) {v b : Profile} (hv : Continuous v) (hb : Continuous b)
    (hx : ∀ t x, HasDerivAt (fun z => v (t,z)) (b (t,x)) x) :
    through b L = face v L - cut v L := by
  unfold through face cut
  rw [triangle hL hb, ← intervalIntegral.integral_sub (f := fun t => v (t,L)) (g := fun x => v (x,x))
    ((hv.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    ((hv.comp (continuous_id.prodMk continuous_id)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  exact intervalIntegral.integral_deriv_eq_sub' (fun z => v (t,z))
    (f' := fun z => b (t,z)) (funext fun z => (hx t z).deriv)
    (fun z _ => (hx t z).differentiableAt) (hb.comp (continuous_const.prodMk continuous_id)).continuousOn

/-- The sides include both transverse directions. A positive flux is outgoing. -/
theorem balance {L : ℝ} (hL : 0 ≤ L) {u v a b side : Profile}
    (hu : Continuous u) (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (ht : ∀ t x, HasDerivAt (fun s => u (s,x)) (a (t,x)) t)
    (hx : ∀ t x, HasDerivAt (fun z => v (t,z)) (b (t,x)) x)
    (law : ∀ z, a z + b z + side z = 0) :
    cut (u-v) L = initial u L - face v L - through side L := by
  have e : side = -a - b := by ext z; simp only [Pi.sub_apply, Pi.neg_apply]; linarith [law z]
  have h : through (-a) L = -through a L := by simp [through, intervalIntegral.integral_neg]
  rw [cut_sub L hu hv, e, through_sub L ha.neg hb, h, time_flux L hu ha ht,
    space_flux hL hv hb hx]
  ring

end
end Theory.NullSlabFlux
