import CheckAngular

/-!
# Sixth-power decay of the Wilson energy-density correlation

The plateau is taken in the unselected mixture. All estimates here
follow from the Wilson and continuum data without a gap assumption.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonAxes WilsonTime
variable {c h α : ℝ} {u w : Raw C} {v : List C.Token}

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WilsonLaplace
open scoped ContDiff
variable {x : Spacetime} {r : ℝ}

def placeFirst : Spacetime →L[ℝ] Points 2 :=
  { toFun := fun y => WithLp.toLp 2 (Fin.cons (α:=fun _ => Spacetime) y (fun _ : Fin 1 => 0))
    map_add' := by
      intro x y
      ext i : 1
      cases i using Fin.cases <;> simp
    map_smul' := by
      intro a x
      ext i : 1
      cases i using Fin.cases <;> simp
    cont := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => Spacetime)).comp
        (f:=fun y => Fin.cons (α:=fun _ => Spacetime) y (fun _ : Fin 1 => 0))
      apply continuous_pi
      intro i
      cases i using Fin.cases
      · exact continuous_id
      exact continuous_const }

theorem placeFirst_at (q : C.Token) (x : Spacetime) :
    (placeFirst x).ofLp = point x (sites [(0,q)]) := by
  funext i
  fin_cases i <;> rfl

theorem placeFirst_separated (p : x ≠ 0) : placeFirst x ∈ WilsonFamily.separated 2 := by
  change Injective (Fin.cons (α:=fun _ => Spacetime) x (fun _ : Fin 1 => 0))
  exact Fin.cons_injective_iff.mpr
    ⟨by simp [p],fun i j _ => Subsingleton.elim i j⟩

theorem placeFirst_eq (x : Spacetime) : placeFirst x = PiLp.single 2 (β:=fun _ : Fin 2 => Spacetime) 0 x := by
  ext i : 1
  change Fin.cons (α:=fun _ => Spacetime) x (fun _ : Fin 1 => 0) i = _
  cases i using Fin.cases <;> simp

end EuclideanData

end Reflected

variable {G : {g : GaugeGroup // g.IsSimple}}

def MatchedModel.energyPair (M : MatchedModel G) := M.data.axisPair M.data.energy

end
end WilsonPublicCheck
