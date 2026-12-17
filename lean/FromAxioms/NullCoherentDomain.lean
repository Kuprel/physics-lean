import FromAxioms.NullEnergyDomain
import FromAxioms.NullCoreBounds

/-!
# Analytic regularity on the coherent core

For these vectors the section integrals, continuity, first moments
and point splitting all follow from the wave profiles. The condition
left to check for the entropy is finiteness at one earlier time.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace LinearDomain

structure Bounds (T : ℝ → ℂ → ℝ) : Prop where
  cont : Continuous (T 0)
  slices : ∀ (S : Set ℂ),
    (∀ u, IntegrableOn (T u) S) ∧
    Continuous (fun u => ∫ y in S, T u y) ∧
    Integrable (fun u => ∫ y in S, T u y) ∧
    Integrable (fun u => u * ∫ y in S, T u y)

theorem Bounds.localCriterion {C : Cut} {x : State C.space} {ℏ m : ℝ} {z : ℂ}
    (h : Bounds (stress x.val ℏ)) (s : SmoothAt x.val ℏ z) :
    Local x ℏ m z ↔
      ∀ᶠ A in 𝓝[>] (0:ℝ), ((Disk.region z A).split C m).Earlier x := by
  refine ⟨fun k => k.patches.mono fun _ d => d.earlier,fun k => ⟨s,h.cont.continuousAt,?_⟩⟩
  filter_upwards [k] with A e
  obtain ⟨i,j,u,v⟩ := h.slices (Disk.disk z A)
  obtain ⟨q,_,_,l⟩ := h.slices (Disk.disk z A)ᶜ
  refine ⟨e,i,?_,?_,Eventually.of_forall q,l.integrableOn⟩
  · unfold flux
    exact j
  · unfold flux
    exact ⟨1,one_pos,u.integrableOn,v.integrableOn⟩

end LinearDomain

private theorem section_estimate (T : ℝ → ℂ → ℝ) (S : Set ℂ)
    (hc : Continuous (fun p : ℂ × ℝ => T p.2 p.1))
    (A : ℂ → ℝ) (B : ℝ → ℝ) (i : MemLp A 2 volume)
    (j : Integrable B) (k : Integrable (fun u => ‖u‖ * B u))
    (q : ∀ u y, ‖T u y‖ ≤ A y ^ 2)
    (w : ∀ u y, ‖T u y‖ ≤ B u * A y ^ 2) :
    (∀ u, IntegrableOn (T u) S) ∧ Continuous (fun u => ∫ y in S, T u y) ∧
    Integrable (fun u => ∫ y in S, T u y) ∧ Integrable (fun u => u * ∫ y in S, T u y) := by
  let m : Measure ℂ := volume.restrict S
  have c (u : ℝ) : Continuous (T u) := hc.comp (continuous_id'.prodMk continuous_const)
  have g : Integrable (fun y => A y ^ 2) m := i.integrable_sq.restrict
  have cont : Continuous (fun u => ∫ y, T u y ∂m) :=
    continuous_of_dominated (F:=T) (μ:=m) (bound:=fun y => A y ^ 2)
      (fun u => (c u).aestronglyMeasurable) (fun u => ae_of_all _ (q u)) g
      (ae_of_all _ fun _ => hc.comp (continuous_const.prodMk continuous_id'))
  have l (u : ℝ) : Integrable (T u) m :=
    g.mono' (c u).aestronglyMeasurable (ae_of_all _ (q u))
  let D := ∫ y, A y ^ 2 ∂m
  have r (u : ℝ) : ‖∫ y, T u y ∂m‖ ≤ B u * D := by
    unfold D
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (l u).norm (g.const_mul (B u)) (w u))
  refine ⟨l,cont,(j.mul_const D).mono' cont.aestronglyMeasurable (ae_of_all _ r),?_⟩
  refine (k.mul_const D).mono' (continuous_id'.mul cont).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  change ‖u * ∫ y, T u y ∂m‖ ≤ ‖u‖ * B u * D
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (r u) (norm_nonneg _)

namespace Core
variable (v : Core) (C : Cut) (ℏ : ℝ)

def prepared : State C.space := ⟨state C v,C.coherent_norm _⟩

theorem stress_cont : Continuous (fun p : ℂ × ℝ => stress (state C v) ℏ p.2 p.1) := by
  simp only [v.canonical]
  exact (v.derivative_cont ℏ).pow 2

theorem section_bounds (S : Set ℂ) :
    (∀ u, IntegrableOn (stress (state C v) ℏ u) S) ∧
    Continuous (fun u => ∫ y in S, stress (state C v) ℏ u y) ∧
    Integrable (fun u => ∫ y in S, stress (state C v) ℏ u y) ∧
    Integrable (fun u => u * ∫ y in S, stress (state C v) ℏ u y) := by
  obtain ⟨A,B,i,j,k,a,b,_,f,d⟩ := v.bounds ℏ
  refine section_estimate (stress (state C v) ℏ) S (v.stress_cont C ℏ) A B i j k ?_ ?_
  · intro u y
    rw [v.canonical,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (f y u) _
  intro u y
  rw [v.canonical,norm_pow,sq]
  exact (mul_le_mul (d y u) (f y u) (norm_nonneg _) (mul_nonneg (a y) (b u))).trans_eq
    (by ring)

theorem regular_state {ℏ : ℝ} (h : 0 < ℏ) (m : ℝ) : RegularState (v.prepared C) ℏ m :=
  ⟨h,ae_of_all _ (v.smooth C ℏ)⟩

theorem stress_zero_cont : Continuous (stress (state C v) ℏ 0) := by
  have restrict (T : ℝ → ℂ → ℝ) (c : Continuous (fun p : ℂ × ℝ => T p.2 p.1)) :
      Continuous (T 0) := c.comp (continuous_id'.prodMk continuous_const)
  exact restrict (stress (state C v) ℏ) (v.stress_cont C ℏ)

theorem local_iff (m : ℝ) (z : ℂ) : Local (v.prepared C) ℏ m z ↔
    ∀ᶠ A in 𝓝[>] (0:ℝ), ((Disk.region z A).split C m).Earlier (v.prepared C) := by
  have q : LinearDomain.Bounds (stress (state C v) ℏ) :=
    ⟨v.stress_zero_cont C ℏ,v.section_bounds C ℏ⟩
  exact LinearDomain.Bounds.localCriterion (x:=v.prepared C) q (v.smooth C ℏ z)

end Core

end
end FromAxioms.NullStress
