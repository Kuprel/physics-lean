import Mathlib
import math.Irreducible

/-!
# Angular projection on a product and continuous descent
-/
namespace Theory.AngularCover
open Set Real
noncomputable section

variable {E : Type*}

def project (p : ℝ × E) : Circle × E := (Circle.exp p.1,p.2)

theorem onto : Function.Surjective (project (E := E)) := by
  rintro ⟨z,x⟩
  exact ⟨((z:ℂ).arg,x),Prod.ext (Circle.exp_arg z) rfl⟩

theorem periods (x y : ℝ × E) :
    project x = project y ↔ x.2 = y.2 ∧ ∃ j : ℤ, x.1 = y.1 + j * (2*π) := by
  rw [project,project,Prod.mk.injEq,Circle.exp_eq_exp,and_comm]

theorem fibers [AddCommGroup E] (x y : ℝ × E) :
    project x = project y ↔ y + -x ∈ AddSubgroup.zmultiples ((2*π,0) : ℝ × E) := by
  rw [AddSubgroup.mem_zmultiples_iff,eq_comm (a := project x),periods]
  constructor
  · rintro ⟨e,j,hj⟩
    refine ⟨j, Prod.ext ?_ ?_⟩
    · change j • (2*π) = y.1 + -x.1
      rw [zsmul_eq_mul]
      linarith
    · change j • (0:E) = y.2 + -x.2
      rw [smul_zero,e,add_neg_cancel]
  · rintro ⟨j,h⟩
    have h₁ : j • (2*π) = y.1 + -x.1 := congrArg Prod.fst h
    have h₂ : j • (0:E) = y.2 + -x.2 := congrArg Prod.snd h
    rw [zsmul_eq_mul] at h₁
    rw [smul_zero, ← sub_eq_add_neg, eq_comm, sub_eq_zero] at h₂
    exact ⟨h₂,j,by linarith⟩

variable [NormedAddCommGroup E] [NormedSpace ℚ E]

theorem covering : IsCoveringMap (project (E := E)) := by
  have ho : IsOpenMap (project (E := E)) :=
    Circle.isCoveringMap_exp.isOpenMap.prodMap (show IsOpenMap (id : E → E) by
      intro s h; simpa using h)
  have hc : Continuous (project (E := E)) :=
    Circle.isCoveringMap_exp.continuous.prodMap continuous_id
  exact ((ho.isQuotientMap hc onto).isAddQuotientCoveringMap_of_addSubgroup
    (AddSubgroup.zmultiples ((2*π,0) : ℝ × E))
    ⟨NormedSpace.discreteTopology_zmultiples _⟩ (fun {x y} => fibers x y)).isCoveringMap

theorem quotient : Topology.IsQuotientMap (project (E := E)) :=
  covering.isQuotientMap onto

variable {Z : Type*}

/-- Evaluation in any branch of the angle gives the same value. -/
def descend (f : ℝ × E → Z) (y : Circle × E) : Z := f ((y.1 : ℂ).arg,y.2)

def Periodic (f : ℝ × E → Z) := ∀ q : E, Function.Periodic (fun x => f (x,q)) (2*π)

omit [NormedAddCommGroup E] [NormedSpace ℚ E] in
theorem factor {f : ℝ × E → Z} (h : Periodic f) {p q : ℝ × E} (hp : project p = project q) :
    f p = f q := by
  obtain ⟨e,j,hj⟩ := (periods p q).mp hp
  change f (p.1,p.2) = f (q.1,q.2)
  rw [e,hj]
  exact (h q.2).int_mul j q.1

omit [NormedAddCommGroup E] [NormedSpace ℚ E] in
theorem at_project {f : ℝ × E → Z} (h : Periodic f) (p : ℝ × E) :
    descend f (project p) = f p :=
  factor h (Prod.ext (Circle.exp_arg _) rfl)

omit [NormedAddCommGroup E] [NormedSpace ℚ E] in
theorem unique {f : ℝ × E → Z} (h : Periodic f) {g : Circle × E → Z}
    (hg : ∀ p, g (project p) = f p) : g = descend f := by
  funext y
  obtain ⟨p,rfl⟩ := onto y
  rw [hg,at_project h]

theorem descends [TopologicalSpace Z] {f : ℝ × E → Z} (h : Periodic f) (c : Continuous f) :
    Continuous (descend f) := by
  rw [quotient.continuous_iff,show descend f ∘ project = f from funext (at_project h)]
  exact c

end
end Theory.AngularCover
