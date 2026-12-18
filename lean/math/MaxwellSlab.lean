import math.MaxwellTensor
import math.SlabSignals

/-!
# A lightlike cut through an electromagnetic field

Measure energy and longitudinal momentum along a spatial line translated
by an arbitrary offset. Work on charges, force and both transverse
divergences are retained. The two integrated balances and the stress
data used in the light-sheet argument follow from the field.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded MaxwellPotential Poynting NullSlabFlux SlabReadings
open scoped ContDiff

def line (w : Space) (z : ℝ × ℝ) : Event := (z.1, w + z.2 • (axis 0).2)

def slab (E B : Field) (w : Space) : NullStress.Stress := tensor E B ∘ line w

def side (w : Space) (g : Scalar) (V : Field) : Profile :=
  (g + dir (axis 1) (V 1) + dir (axis 2) (V 2)) ∘ line w

def sideEnergy (E B j : Field) (w : Space) := side w (work j E) (flow 1 E B)

def sideForce (E B j : Field) (ρ : Scalar) (w : Space) :=
  side w (force E B j ρ 0) (stress E B 0)

variable {E B j : Field} {ρ f : Scalar} (w : Space)

theorem line_continuous : Continuous (line w) :=
  continuous_fst.prodMk (continuous_const.add (continuous_snd.smul continuous_const))

theorem line_derivative (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun s => f (line w (t,s))) (dir (axis 0) f (line w (t,x))) x := by
  have h : HasDerivAt (fun s => w + s • (axis 0).2) (axis 0).2 x := by
    simpa using ((hasDerivAt_id' x).smul_const (axis 0).2).const_add w
  have hl : HasDerivAt (fun s => line w (t,s)) (axis 0) x :=
    (hasDerivAt_const x t).prodMk h
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hl)

theorem slab_energy : NullStress.energy (slab E B w) = energy 1 1 E B ∘ line w := rfl

theorem slab_current : NullStress.current (slab E B w) = flow 1 E B 0 ∘ line w := by
  funext z
  exact neg_neg _

theorem slab_pressure : NullStress.pressure (slab E B w) = stress E B 0 0 ∘ line w := rfl

theorem slab_continuous (h : MaxwellLaws E B j ρ) : Continuous (slab E B w) := by
  apply continuous_matrix
  intro i k
  cases i using Fin.cases <;> cases k using Fin.cases
  · exact (energy_smooth h.toEquations).continuous.comp (line_continuous w)
  · exact (flow_smooth h.toEquations _).continuous.neg.comp (line_continuous w)
  · exact (flow_smooth h.toEquations _).continuous.neg.comp (line_continuous w)
  · exact (stress_regular h _ _).continuous.comp (line_continuous w)

private theorem strip_rate {q g : Scalar} {V : Field} (h : dir T q = -g - div V) (z) :
    matchesRate (dir T q (line w z)) (-(dir (axis 0) (V 0) (line w z) + side w g V z)) := by
  apply matches_iff.mpr
  simp only [h,Pi.sub_apply,Pi.neg_apply,div_at,Fin.sum_univ_three,side,
    Function.comp_apply,Pi.add_apply]
  ring

/-- All ten slab conditions for the field, including the two finite-time balances. -/
theorem integrated (h : MaxwellLaws E B j ρ) :
    Integrated (slab E B w) (sideEnergy E B j w) (sideForce E B j ρ w) := by
  have e := energy_smooth h.toEquations
  have s := flow_smooth h.toEquations 0
  have p := stress_regular h 0 0
  have rate : dir T (energy 1 1 E B) = -work j E - div (flow 1 E B) := by
    funext x
    rw [local_balance h.toEquations,Pi.sub_apply,Pi.neg_apply,div_at]
  apply stress_iff.mp
  refine ⟨slab_continuous w h,fun _ => matches_iff.mpr rfl,?_⟩
  rw [slab_energy,slab_current,slab_pressure]
  refine ⟨dir T _ ∘ line w,dir (axis 0) _ ∘ line w,dir T _ ∘ line w,dir (axis 0) _ ∘ line w,
    (smooth_dir _ e).continuous.comp (line_continuous w),
    (smooth_dir _ s).continuous.comp (line_continuous w),
    (smooth_dir _ s).continuous.comp (line_continuous w),
    (smooth_dir _ p).continuous.comp (line_continuous w),?_,?_,?_,?_,?_,?_⟩
  · exact fun t x => time_derivative e (line w (t,x)).2 t
  · exact line_derivative w s
  · exact fun t x => time_derivative s (line w (t,x)).2 t
  · exact line_derivative w p
  · exact strip_rate w rate
  · exact strip_rate w (momentum h 0)

theorem causal_integrated {J : Covector} (hj : ContDiff ℝ ∞ J) (hc : HasCompactSupport J)
    (h : divergence J = 0) :
    let E := electric (causalStrength J)
    let B := magnetic (causalStrength J)
    Integrated (slab E B w) (sideEnergy E B (current J) w)
      (sideForce E B (current J) (charge J) w) :=
  integrated w (from_current hj hc h)

theorem null_cut (h : MaxwellLaws E B j ρ) {L : ℝ} (hL : 0 ≤ L) :
    NullSlabFlux.cut (NullStress.nullFlux (slab E B w)) L =
      initial (energy 1 1 E B ∘ line w) L - initial (flow 1 E B 0 ∘ line w) L -
        NullStress.outgoing (slab E B w) (sideEnergy E B j w) (sideForce E B j ρ w) L := by
  rw [(integrated w h).null_balance hL,slab_energy,slab_current]

end
end Theory.Electrodynamics
