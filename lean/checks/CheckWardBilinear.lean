import checks.CheckWardPositions
import CheckPowerValues

/-!
# Linearity and centering in a selected two-point function

The first argument can be in any grade. The grade-five case is
needed for the divergence and the grade-four case for the trace.
-/
namespace WilsonPublicCheck.Stress
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Trace
open Reflected.EuclideanData (placeFirst placeFirst_eq placeFirst_separated)
variable {x : Points 2}

theorem first_linear (a : TableLaws T) (p : x ∈ WilsonFamily.separated 2) (v : T.Field 4) :
    ∃ L : T.labels.carrier →ₗ[ℂ] ℂ, ∀ u : T.Tag,
      T.correlation (some T.selected) ![u,⟨4,v⟩] x = L (T.toLabel u.1 u.2) := by
  obtain ⟨M,e⟩ := a.multilinear (some T.selected) 2 x p
  refine ⟨M.toLinearMap (fun _ => T.toLabel 4 v) 0,?_⟩
  intro u
  rw [e]
  apply congrArg M
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.update_self]; rfl
  | succ i => rw [Function.update_of_ne (Fin.succ_ne_zero _)]; fin_cases i; rfl

theorem left_linear (a : TableLaws T) (p : x ∈ WilsonFamily.separated 2) (v : T.Field 4) :
    ∃ L : T.Field 4 →ₗ[ℂ] ℂ, ∀ u, two (T:=T) u v x = L u := by
  obtain ⟨L,e⟩ := first_linear a p v
  exact ⟨L.comp (T.toLabel 4),fun u => e ⟨4,u⟩⟩

theorem separated_flip (p : x ∈ WilsonFamily.separated 2) :
    Trace.exchange x ∈ WilsonFamily.separated 2 :=
  fun _ _ h => (Equiv.swap (0:Fin 2) 1).injective (p h)

theorem right_linear (h : T.Reconstructed) (a : TableLaws T)
    (p : x ∈ WilsonFamily.separated 2) (u : T.Field 4) :
    ∃ L : T.Field 4 →ₗ[ℂ] ℂ, ∀ v, two (T:=T) u v x = L v := by
  obtain ⟨L,e⟩ := left_linear a (separated_flip p) u
  exact ⟨L,fun v => (flip h u v p).trans (e v)⟩

theorem expand_square (h : T.Reconstructed) (a : TableLaws T) (p : x ∈ WilsonFamily.separated 2)
    (u v : T.Field 4) (c : ℝ) :
    (two (T:=T) (u+(c:ℂ) • v) (u+(c:ℂ) • v) x).re = (two (T:=T) u u x).re +
    c^2*(two (T:=T) v v x).re + c*((two (T:=T) u v x).re+(two (T:=T) v u x).re) := by
  obtain ⟨L,e⟩ := left_linear a p (u+(c:ℂ) • v)
  obtain ⟨A,r⟩ := right_linear h a p u
  obtain ⟨B,s⟩ := right_linear h a p v
  rw [e,map_add,map_smul,← e,← e,r,s]
  simp only [r,s,map_add,map_smul,Complex.add_re,smul_eq_mul,Complex.re_ofReal_mul]
  ring

theorem located (z : Spacetime) : placeFirst z = points (z,0) := by
  apply unpack.injective
  rfl

theorem one_centered (b : T.TraceTest) (a : TableLaws T) :
    onePoint (T:=T) T.centeredTrace 0 = 0 := by
  rw [centered_one b a,show onePoint (T:=T) T.stressTrace 0 = vacuumValue T from rfl,sub_self]

def G (T : Hierarchy C) (z : Spacetime) (i j : Axis) :=
  (two (T:=T) (T.stress i j) T.centeredTrace (placeFirst z)).re

theorem sum_entry (b : T.TraceTest) (a : TableLaws T) {z : Spacetime} (p : z ≠ 0) :
    ∑ i, G T z i i = (two (T:=T) T.centeredTrace T.centeredTrace (placeFirst z)).re := by
  have m := placeFirst_separated p
  have y : placeFirst z 1 = 0 := rfl
  obtain ⟨L,e⟩ := left_linear a m T.centeredTrace
  rw [centered_two b m,y,one_centered b a,mul_zero,sub_zero,e,stressTrace,map_sum,Complex.re_sum]
  simp only [G,e]

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.first_linear
#print axioms WilsonPublicCheck.Stress.left_linear
#print axioms WilsonPublicCheck.Stress.separated_flip
#print axioms WilsonPublicCheck.Stress.right_linear
#print axioms WilsonPublicCheck.Stress.expand_square
#print axioms WilsonPublicCheck.Stress.located
#print axioms WilsonPublicCheck.Stress.one_centered
#print axioms WilsonPublicCheck.Stress.G
#print axioms WilsonPublicCheck.Stress.sum_entry
