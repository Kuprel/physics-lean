import math.AdSStress
import math.AngularCover

/-!
# Periodic profiles and the exact descent criterion for Bondi data
-/
namespace Theory.AdSCylinder
open Theory.AdSBoundary Theory.AdSGravity Real
open scoped ContDiff Topology
noncomputable section

abbrev Cover := ℝ × ℝ × ℝ
abbrev Cylinder := Circle × ℝ × ℝ
abbrev Boundary := Circle × ℝ

def pairAt (f : AdSBoundary.Field × AdSBoundary.Field) (p : Cover) : ℝ × ℝ :=
  (value f.1 ![p.2.1,p.2.2,p.1],value f.2 ![p.2.1,p.2.2,p.1])

def Repeats (F : Profile × Profile) : Prop :=
  Function.Periodic F.1.val (2*π) ∧ Function.Periodic F.2.val (2*π)

abbrev Profiles := {F : Profile × Profile // Repeats F}

def Invariant {L : ℝ} (s : Solutions L) := AngularCover.Periodic (pairAt s.val)

abbrev Global (L : ℝ) := {s : Solutions L // Invariant s}

variable {L : ℝ}

theorem values (hL : L ≠ 0) (s : Solutions L) (t q x : ℝ) :
    let y := pairAt s.val (x,t,q)
    y.1 + y.2 = ((correspondence hL s).1).val (t+x) ∧
    y.1 - y.2 = ((correspondence hL s).2).val (t-x) :=
  solution_values hL s t q x

theorem invariant_iff (hL : L ≠ 0) (s : Solutions L) :
    Invariant s ↔ Repeats (correspondence hL s) := by
  constructor
  · intro h
    have inv (t : ℝ) : pairAt s.val (0+2*π,t,0) = pairAt s.val (0,t,0) := h (t,0) 0
    constructor
    · intro u
      have a := (values hL s u 0 (0+2*π)).1
      have b := (values hL s u 0 0).1
      rw [inv] at a
      simpa using a.symm.trans b
    · intro u
      have a := (values hL s (u+2*π) 0 (0+2*π)).2
      have b := (values hL s (u+2*π) 0 0).2
      rw [inv] at a
      simpa using b.symm.trans a
  · rintro ⟨l,r⟩ ⟨t,q⟩ x
    obtain ⟨e,f⟩ := values hL s t q x
    obtain ⟨g,i⟩ := values hL s t q (x+2*π)
    rw [← add_assoc,l] at g
    rw [← sub_sub,sub_eq_add_neg (t-x),r.neg] at i
    dsimp only
    apply Prod.ext <;> linarith

def correspondenceOnCylinder (hL : L ≠ 0) : Global L ≃ Profiles where
  toFun s := ⟨correspondence hL s.val,(invariant_iff hL _).mp s.2⟩
  invFun F := ⟨(correspondence hL).symm F.val, (invariant_iff hL _).mpr (by
    rw [Equiv.apply_symm_apply]; exact F.2)⟩
  left_inv s := Subtype.ext ((correspondence hL).symm_apply_apply s.val)
  right_inv F := Subtype.ext ((correspondence hL).apply_symm_apply F.val)

def coefficients {L : ℝ} (s : Global L) : Cylinder → ℝ × ℝ :=
  AngularCover.descend (pairAt s.val.val)

theorem coefficients_lift (s : Global L) (p : Cover) :
    coefficients s (AngularCover.project p) = pairAt s.val.val p :=
  AngularCover.at_project s.2 p

theorem smooth_lift (s : Global L) :
    ContDiff ℝ ∞ (coefficients s ∘ AngularCover.project) := by
  rw [show coefficients s ∘ AngularCover.project = pairAt s.val.val from
    funext (coefficients_lift s)]
  have e : ContDiff ℝ ∞ (fun p : Cover => ![p.2.1,p.2.2,p.1]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact ((Curvature.smooth_contDiff _).comp e).prodMk ((Curvature.smooth_contDiff _).comp e)

theorem coefficients_cont (s : Global L) : Continuous (coefficients s) :=
  AngularCover.quotient.continuous_iff.mpr (smooth_lift s).continuous

/-- Periodicity is also necessary for any single-valued realization. -/
theorem descent_iff (hL : L ≠ 0) (s : Solutions L) :
    (∃! B : Cylinder → ℝ × ℝ, ∀ p, B (AngularCover.project p) = pairAt s.val p) ↔
      Repeats (correspondence hL s) := by
  rw [← invariant_iff hL]
  constructor
  · rintro ⟨B,h,_⟩ q x
    have e : AngularCover.project (x+2*π,q) = AngularCover.project (x,q) :=
      (AngularCover.periods _ _).mpr ⟨rfl,1,by simp⟩
    exact (h (x+2*π,q)).symm.trans ((congrArg B e).trans (h (x,q)))
  · intro h
    exact ⟨coefficients ⟨s,h⟩,coefficients_lift ⟨s,h⟩,fun _ hb => AngularCover.unique h hb⟩

theorem waves (hL : L ≠ 0) (s : Global L) (t q x : ℝ) :
    let F := (correspondenceOnCylinder hL s).val
    let c := coefficients s (Circle.exp x,t,q)
    c.1 + c.2 = F.1.val (t+x) ∧ c.1 - c.2 = F.2.val (t-x) := by
  have e : coefficients s (Circle.exp x,t,q) = pairAt s.val.val (x,t,q) :=
    coefficients_lift s (x,t,q)
  simp only [e]
  exact values hL s.val t q x

end
end Theory.AdSCylinder
