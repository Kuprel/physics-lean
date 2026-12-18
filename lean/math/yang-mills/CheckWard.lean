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

def signal (T : Hierarchy C) (v : Fin n → T.Tag) (x : Points n) (b a : Axis) (y : Spacetime) :=
  T.correlation none (first ⟨4,T.stress a b⟩ v) (Ward.prepend y x)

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

theorem signal_read (w : Raw C) (a b : Axis) (y : Point) :
    signal T (marks T w) (WithLp.toLp 2 (sites w)) b a y =
      read T none ((y,E.tensor a b)::w) := by
  rw [read_cons,tensor,E.token_eq]
  rfl

include E

theorem signal_regular (v : Fin n → T.Tag) (h : Injective x.ofLp) (b a : Axis) :
    Regular x.ofLp (signal T v x b a) := by
  intro y k
  have m : Ward.prepend y x ∈ WilsonFamily.separated (n+1) :=
    Fin.cons_injective_iff.mpr ⟨k,h⟩
  have d := (E.continuum.reconstruction.smooth none (first ⟨4,T.stress a b⟩ v)).continuousOn
  exact (d.continuousAt ((WilsonFamily.separated _).isOpen.mem_nhds m)).comp
    (f:=fun y => Ward.prepend y x) (continuous_prepend x).continuousAt

theorem signal_perm (v : Fin n → T.Tag) (h : Injective x.ofLp) (b a : Axis)
    (π : Equiv.Perm (Fin n)) (y : Point) (k : y ∉ range x.ofLp) :
    signal T (v ∘ π) (permute π x) b a y = signal T v x b a y := by
  have l : first ⟨4,T.stress a b⟩ (v ∘ π) =
      (first ⟨4,T.stress a b⟩ v) ∘ extendPerm π := by
    funext i
    cases i using Fin.cases <;> rfl
  have r : point y (permute π x).ofLp = point y x.ofLp ∘ extendPerm π := by
    funext i
    cases i using Fin.cases <;> rfl
  change momentAt T (first ⟨4,T.stress a b⟩ (v ∘ π)) (point y (permute π x).ofLp) = _
  rw [l,r]
  exact E.reindex _ _ (Fin.cons_injective_iff.mpr ⟨k,h⟩)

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

theorem ward_zero (v : Fin (n+1) → T.Tag) {x : Points (n+1)} (h : Injective x.ofLp)
    (b : Axis) {χ : Cutoff} (k : Patch x.ofLp {0} χ) :
    balance (signal T v x b) χ = slotD T v x b 0 := by
  have l : Ward.Window x χ :=
    ⟨k.regular,k.compact,k.near_one (Finset.mem_singleton_self _),
      fun i => k.off (Finset.notMem_singleton.mpr i.succ_ne_zero)⟩
  have r : v = first ⟨(v 0).1,(v 0).2⟩ (Fin.tail v) := (Fin.cons_self_tail v).symm
  conv_lhs => rw [r]
  conv_rhs => rw [r]
  exact E.stress.translation none x h _ (Fin.tail v) χ l b

theorem ward_slot (v : Fin (n+1) → T.Tag) {x : Points (n+1)} (h : Injective x.ofLp)
    (b : Axis) (i : Fin (n+1)) {χ : Cutoff} (k : Patch x.ofLp {i} χ) :
    balance (signal T v x b) χ = slotD T v x b i := by
  let π : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 i
  have r : π.symm i = 0 := by simp [π]
  have p : Patch (permute π x).ofLp {0} χ := by
    refine ⟨k.toSmooth,?_⟩
    intro j
    have e : π j = i ↔ j = 0 := by rw [← r,Equiv.eq_symm_apply]
    simpa only [permute_ofLp,comp_apply,Finset.mem_singleton,e] using k.localValue (π j)
  rw [← E.slot_perm v h b π i,r,← E.ward_zero _ (permute_sites π h) _ p]
  exact balance_congr k.flat (fun a y hy => (E.signal_perm v h b a π y hy).symm)

theorem ward_group (v : Fin n → T.Tag) (h : Injective x.ofLp) (b : Axis)
    {s : Finset (Fin n)} (a : s.Nonempty) {χ : Cutoff} (k : Patch x.ofLp s χ) :
    balance (signal T v x b) χ = ∑ i ∈ s, slotD T v x b i := by
  apply balance_patch h (E.signal_regular v h b) _ _ a k
  intro i φ u
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact E.ward_slot v h b i u

theorem ward_derivative (v : Fin n → T.Tag) (h : Injective x.ofLp) (b : Axis)
    {s : Finset (Fin n)} (a : s.Nonempty) {χ : Cutoff} (k : Patch x.ofLp s χ) :
    HasDerivAt (fun t : ℝ => (T.correlation none v (x + t • velocity s (axis b))).re)
      (balance (signal T v x b) χ).re 0 := by
  rw [E.ward_group v h b a k]
  exact group_deriv (E.moment_diff v h) s (axis b)

end EuclideanData

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.signal_regular
#print axioms WilsonPublicCheck.Reflected.EuclideanData.ward_group
#print axioms WilsonPublicCheck.Reflected.EuclideanData.ward_derivative
