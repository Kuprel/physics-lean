import FromAxioms.NullProbeLimit

/-!
# Totality of the smooth scalar profiles

Translate a single bump in the affine coordinate to separate its
momentum support. A countable family of such supports covers the
rapidity axis. This proves totality without including the zero mode.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

namespace Mode

variable (v w : Mode)

def add : Mode where
  f := v.f + w.f
  smooth := v.smooth.add w.smooth
  compact := v.compact.add w.compact
  forward := (tsupport_add _ _).trans (union_subset v.forward w.forward)

def multiply (c : ℝ → ℂ) (h : ContDiff ℝ ∞ c) : Mode where
  f := fun x => c x * v.f x
  smooth := h.mul v.smooth
  compact := v.compact.mul_left
  forward := (tsupport_mul_subset_right (f:=c) (g:=v.f)).trans v.forward

def times (c : ℂ) := v.multiply (fun _ => c) contDiff_const

theorem amplitude_add (r : ℝ) :
    (v.add w).amplitude r = v.amplitude r + w.amplitude r := by
  simp [add,amplitude,value,mul_add]

theorem amplitude_times (c : ℂ) (r : ℝ) :
    (v.times c).amplitude r = c * v.amplitude r := by
  simp [times,multiply,amplitude,value,mul_left_comm]

theorem potential_add (ℏ u : ℝ) :
    (v.add w).potential ℏ u = v.potential ℏ u + w.potential ℏ u := by
  have i (a : Mode) : Integrable (fun r => LightFront.unit (-momentum r*u) * a.amplitude r) :=
    ((show Continuous (fun r => LightFront.unit (-momentum r*u)) by unfold momentum LightFront.unit;fun_prop).mul
      a.continuous).integrable_of_hasCompactSupport a.compact_rapidity.mul_left
  simp only [potential,amplitude_add,mul_add,integral_add (i v) (i w)]

theorem potential_times (c : ℂ) (ℏ u : ℝ) :
    (v.times c).potential ℏ u = c * v.potential ℏ u := by
  simp only [potential,amplitude_times,mul_left_comm (LightFront.unit _) c,integral_const_mul]
  ring

def translate (b : ℝ) := v.multiply (fun p => LightFront.unit (p*b)) (by
  have d : ContDiff ℝ ∞ (fun p : ℝ => ((p*b:ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)
  exact (d.mul contDiff_const).cexp)

theorem translated (b : ℝ) :
    (v.translate b).ket = longitudinalPhase b v.ket := by
  apply Lp.ext
  filter_upwards [(v.translate b).ket_ae,v.ket_ae,rotate_ae (momentum_meas.mul_const b) v.ket]
    with p a h c
  rw [a,longitudinalPhase,c,h]
  simp [translate,multiply,amplitude,value,mul_left_comm]

theorem visible (r : ℝ) : ∃ v : Mode, v.amplitude r ≠ 0 := by
  obtain ⟨f,h,c,s,_,e⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (Ioi_mem_nhds (momentum_pos r))
  let v : Mode := ⟨fun t => (f t:ℂ),ofRealCLM.contDiff.comp s,
    c.comp_left (g:=fun r : ℝ => (r:ℂ)) ofReal_zero,
    (tsupport_comp_subset (g:=fun r : ℝ => (r:ℂ)) ofReal_zero _).trans h⟩
  refine ⟨v,?_⟩
  simp [v,amplitude,value,e,(momentum_pos r).ne']

theorem total : CyclicIsometry.Total Mode.ket := by
  intro x h
  have m : MeasurableEmbedding momentum :=
    (show Continuous momentum by unfold momentum;fun_prop).measurableEmbedding momentum_inj
  have j (v : Mode) : ∀ᵐ r, x r = 0 ∨ v.amplitude r = 0 := by
    have k (L : StrongDual ℝ ℝ) :
        ⟪x,rotate (L.continuous.measurable.comp m.measurable) v.ket⟫_ℂ = 0 := by
      have e : rotate (L.continuous.measurable.comp m.measurable) v.ket =
          (v.translate (L 1)).ket := by
        rw [translated]
        apply Lp.ext
        filter_upwards [rotate_ae (L.continuous.measurable.comp m.measurable) v.ket,
          rotate_ae (momentum_meas.mul_const (L 1)) v.ket] with r a b
        have i : L (momentum r) = momentum r * L 1 := by
          simpa only [smul_eq_mul,mul_one] using L.map_smul (momentum r) (1:ℝ)
        rw [a,longitudinalPhase,b,Function.comp_apply,i]
      rw [e,← inner_conj_symm,h,map_zero]
    filter_upwards [separate m k,v.ket_ae] with r a b
    exact a.imp_right (fun d => b.symm.trans d)
  let S := fun v : Mode => {r | v.amplitude r ≠ 0}
  have o (v : Mode) : IsOpen (S v) := isOpen_ne_fun v.continuous continuous_const
  have cover : (univ : Set ℝ) ⊆ ⋃ v, S v := fun r _ => mem_iUnion.mpr (visible r)
  obtain ⟨s,hs,hc⟩ := isLindelof_univ.elim_countable_subcover _ o cover
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have all : ∀ᵐ r, ∀ v ∈ s, x r = 0 ∨ v.amplitude r = 0 :=
    (ae_ball_iff hs).mpr (fun v _ => j v)
  filter_upwards [all] with r hr
  obtain ⟨f,hf,hp⟩ := mem_iUnion₂.mp (hc (mem_univ r))
  exact (hr f hf).resolve_right hp

end Mode

end
end FromAxioms.NullStress
