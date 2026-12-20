import math.EventNormalMode

/-!
# Two probabilities on the normal axis

At a single untimed endpoint compare an unshifted input and a
normal position shift, using the same output momentum shift.
Two log probabilities determine the normal tidal coefficient
unless the displacement response vanishes. They also predict the
other reference probability with the opposite type of output shift.
-/
namespace Theory.EventGeometry.Spherical.Normal
noncomputable section
open Real Matrix Orbital JacobiEvolution Coupled Weyl Weyl.Model WithLp
open scoped Matrix.Norms.Operator

private theorem row_norm {U V : Mat} {a b : ℝ}
    (u : ∀ j, U 1 j = a*(1:Mat) 1 j) (v : ∀ j, V 1 j = b*(1:Mat) 1 j) :
    ‖pulled U V 1‖^2 = b^2+a^2 := by
  rw [pulled,prod_norm_sq_eq_of_L2]
  simp [point,unitAxis,EuclideanSpace.norm_sq_eq,Matrix.toLpLin_apply,u,v,
    Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]

def zero (p : Snapshot) := p.1.base 1
def shift (p : Snapshot) := p.1.position 1 1
def target (p : Snapshot) := p.2.base 1

def response (x y : ℝ) := (Relational.cost y - Relational.cost x - 1)/2
def tide (x y : ℝ) := 1+(1-Relational.cost x)/(response x y)^2

structure PairLaw (v b x y z : ℝ) : Prop where
  plain : x = exp (-π*(1+(1-v)*b^2))
  displaced : y = exp (-π*(1+(1-v)*b^2+1+2*b))
  other : z = exp (-π*(1+(v^2-v)*b^2))

theorem law (S : Site) {Q : Mat} (o : Aligned Q) (t : ℝ) :
    let p := Full.sample (S.experiment Q) t
    PairLaw S.vertical (drift S.vertical t) (zero p) (shift p) (target p) := by
  let F := S.experiment Q
  let v := S.vertical
  let b := drift v t
  have vp : 0 < v := div_pos S.ha S.positive
  have e := (mode S o).transfer vp t
  have n : osc v t^2 + v*b^2 = 1 := norm vp t
  have u : ‖pulled (A F t) (B F t) 1‖^2 = 1+(1-v)*b^2 := by
    rw [row_norm (fun j => (e j).1) (fun j => (e j).2.1)]
    change b^2 + osc v t^2 = _
    linarith only [n]
  have w : ‖pulled (C F t) (D F t) 1‖^2 = 1+(v^2-v)*b^2 := by
    rw [row_norm (fun j => (e j).2.2.1) (fun j => (e j).2.2.2)]
    change osc v t^2 + (-(v*b))^2 = _
    linarith only [n]
  have k : B F t 1 1 = b := by rw [(e 1).2.1,one_apply_eq,mul_one]
  change PairLaw v b (zero (Full.sample F t)) (shift (Full.sample F t)) (target (Full.sample F t))
  rw [Full.sample_eq]
  constructor <;> simp only [zero,shift,target,encode,u,w,k]

namespace PairLaw
variable {v b x y z : ℝ} (h : PairLaw v b x y z)
include h

theorem costs :
    Relational.cost x = 1+(1-v)*b^2 ∧ Relational.cost y = 1+(1-v)*b^2+1+2*b := by
  rw [h.plain,h.displaced,Relational.cost,Relational.cost,log_exp,log_exp]
  constructor <;> field_simp

theorem signed : response x y = b := by rw [response,h.costs.1,h.costs.2]; ring

theorem recover (k : response x y ≠ 0) :
    tide x y = v ∧ z = exp (-π*(1+(tide x y^2-tide x y)*response x y^2)) := by
  rw [h.signed] at k
  have e : tide x y = v := by
    rw [tide,h.signed,h.costs.1]
    field_simp
    ring
  exact ⟨e,by rw [e,h.signed,h.other]⟩

theorem equal (a : y = x) : b = -(1/2) ∧ v = 5-4*Relational.cost x := by
  have g := h.signed
  rw [response,a] at g
  have k : b = -(1/2) := by linarith only [g]
  exact ⟨k,by rw [h.costs.1,k]; ring⟩

end PairLaw
end
end Theory.EventGeometry.Spherical.Normal
