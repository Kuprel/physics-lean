import CheckShell
import math.WilsonSlots

/-!
# The translation law for an arbitrary group of insertions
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

open WilsonShell WilsonFlux
open scoped ContDiff

variable {x : Points n}

def slotD (T : Hierarchy C) (v : Fin n → T.Tag) (x : Points n) (b : Axis) (i : Fin n) :=
  fderiv ℝ (T.correlation none v) x (PiLp.single 2 i (axis b))

theorem continuous_prepend (x : Points n) : Continuous fun y => Ward.prepend y x := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => Spacetime)).comp
    (f:=fun y => (Ward.prepend y x).ofLp)
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · exact continuous_id
  exact continuous_const

def extendPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun i => (π i).succ)
  invFun := Fin.cases 0 (fun i => (π.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

def permute (π : Equiv.Perm (Fin n)) : Points n ≃ₗᵢ[ℝ] Points n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ Spacetime π.symm

theorem permute_ofLp (π : Equiv.Perm (Fin n)) (x : Points n) :
    (permute π x).ofLp = x.ofLp ∘ π := rfl

theorem permute_sites (π : Equiv.Perm (Fin n)) (h : Injective x.ofLp) :
    Injective (permute π x).ofLp := h.comp π.injective

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

include E

theorem moment_diff (v : Fin n → T.Tag) (h : Injective x.ofLp) :
    DifferentiableAt ℝ (T.correlation none v) x :=
  ((E.continuum.reconstruction.smooth none v).differentiableOn (by simp)).differentiableAt
    ((WilsonFamily.separated _).isOpen.mem_nhds h)

theorem slot_perm (v : Fin n → T.Tag) (h : Injective x.ofLp) (b : Axis)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    slotD T (v ∘ π) (permute π x) b (π.symm i) = slotD T v x b i := by
  have k : T.correlation none (v ∘ π) ∘ (permute π) =ᶠ[𝓝 x] T.correlation none v := by
    filter_upwards [(WilsonFamily.separated _).isOpen.mem_nhds
      (show x ∈ WilsonFamily.separated _ from h)] with y hy
    exact E.continuum.reconstruction.permutation none v y hy π
  have j : permute π (PiLp.single 2 i (axis b)) = PiLp.single 2 (π.symm i) (axis b) :=
    LinearIsometryEquiv.piLpCongrLeft_single π.symm i (axis b)
  have d : DifferentiableAt ℝ (T.correlation none (v ∘ π)) (permute π x) :=
    E.moment_diff _ (permute_sites π h)
  unfold slotD
  rw [← j]
  exact commute_deriv _ _ _ _ _ d k

end EuclideanData

end Reflected

end
end WilsonPublicCheck
