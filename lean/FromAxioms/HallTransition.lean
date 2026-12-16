import FromAxioms.HallConnection
import FromAxioms.HallDeterminant

/-!
# Determinants of changes of occupied frame

If two points have the same occupied projector, the transition
commutes with the reference splitting. Extend its occupied block by
the identity on the complement to take an ordinary square determinant.
The corner identity is an exact multiplicative cocycle.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}

def block (E A : M n) := E*A + (1-E)

theorem block_product {E A : M n} (he : E*E = E) (hc : A*E = E*A) (B : M n) :
    block E A * block E B = block E (A*B) := by
  have h₁ : E*A*E = E*A := by rw [mul_assoc,hc,← mul_assoc,he]
  have h₂ : (1-E)*E = 0 := by rw [sub_mul,one_mul,he,sub_self]
  have h₃ : E*A*(1-E) = 0 := by rw [mul_sub,mul_one,h₁,sub_self]
  unfold block
  rw [add_mul,mul_add,mul_add,h₃,← mul_assoc,h₁,← mul_assoc (1-E),h₂,zero_mul,
    mul_sub (1-E),mul_one,h₂,sub_zero,add_zero,zero_add,Matrix.mul_assoc]

namespace Frame
variable {Q : Point → M n} (F : Frame Q)

def change (p q : Point) : M n := F.V p * F.W q
def overlap (p q : Point) := block F.E (F.change p q)
def delta (p q : Point) := det (F.overlap p q)

theorem ch_self (p : Point) : F.change p p = 1 := F.left p

theorem ch_prod (p q r : Point) : F.change p q * F.change q r = F.change p r := by
  rw [change,change,change,← mul_assoc,Matrix.mul_assoc (F.V p),F.right,mul_one]

theorem comm {p q : Point} (he : Q p = Q q) :
    F.change p q * F.E = F.E * F.change p q := by
  have hc : F.E * F.V p = F.V p * Q p := by
    rw [← F.reduced p,Matrix.mul_assoc _ (F.W p),F.right,mul_one]
  rw [change,Matrix.mul_assoc,← F.intertwines,← he,← Matrix.mul_assoc,← hc,Matrix.mul_assoc]

theorem product {p q : Point} (he : Q p = Q q) (r : Point) :
    F.overlap p q * F.overlap q r = F.overlap p r := by
  rw [overlap,overlap,overlap,block_product F.idem (F.comm he),F.ch_prod]

theorem inverse {p q : Point} (he : Q p = Q q) :
    F.overlap p q * F.overlap q p = 1 := by
  rw [F.product he,overlap,F.ch_self,block,mul_one,add_sub_cancel]

theorem determinant_ne {p q : Point} (he : Q p = Q q) : F.delta p q ≠ 0 := by
  have hh := congrArg Matrix.det (F.inverse he)
  rw [det_mul,det_one] at hh
  exact left_ne_zero_of_mul_eq_one hh

theorem delta_prod {p q : Point} (he : Q p = Q q) (r : Point) :
    F.delta p q * F.delta q r = F.delta p r := by
  rw [delta,delta,delta,← det_mul,F.product he]
end Frame


theorem block_factor {E A : M n} (he : E*E = E) (hc : A*E = E*A) (X : M n) :
    block E A * (E*X) = E * (A*X) := by
  rw [block,add_mul,← mul_assoc,Matrix.mul_assoc E A E,hc,← mul_assoc,he,
    ← mul_assoc (1-E),sub_mul,one_mul,he,sub_self,zero_mul,add_zero,Matrix.mul_assoc]

namespace Frame
variable {Q : Point → M n} (F : Frame Q)

def variation (p q u v : Point) :=
  d F.V u p * F.W q + F.V p * d F.W v q

theorem variation_eq (p q u v : Point) :
    F.variation p q u v = -(F.B u p * F.change p q) + F.change p q * F.B v q := by
  rw [variation,F.dinv,change,Matrix.mul_assoc,neg_mul]
  congr 1
  rw [B,← Matrix.mul_assoc,Matrix.mul_assoc (F.V p),F.right,mul_one]

theorem reduced_trace {p q : Point} (he : Q p = Q q) (u v : Point) :
    trace (F.overlap q p * (F.E * F.variation p q u v)) = F.form v q - F.form u p := by
  rw [overlap,block_factor F.idem (F.comm he.symm),F.variation_eq,
    mul_add,mul_neg,← Matrix.mul_assoc _ (F.change p q) _,F.ch_prod,F.ch_self,one_mul,
    mul_add,mul_neg,trace_add,trace_neg]
  have hr : trace (F.E * (F.change q p * (F.B u p * F.change p q))) = F.form u p := by
    rw [← Matrix.mul_assoc,← F.comm he.symm,Matrix.mul_assoc,
      ← Matrix.mul_assoc F.E,← Matrix.mul_assoc,trace_conj (F.ch_prod p q p |>.trans (F.ch_self p))]
    rfl
  rw [hr,add_comm,sub_eq_add_neg]
  rfl

theorem delta_deriv {a b : ℝ → Point} {t : ℝ} {u v : Point}
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) (he : Q (a t) = Q (b t)) :
    HasDerivAt (fun r => F.delta (a r) (b r))
      (F.delta (a t) (b t) * (F.form v (b t) - F.form u (a t))) t := by
  have hv := (F.invReg.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t ha
  have hw := (F.reg.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t hb
  have hd : HasDerivAt (fun r => F.overlap (a r) (b r))
      (F.E * F.variation (a t) (b t) u v) t :=
    (((hv.mul hw).const_mul F.E).add_const (1-F.E))
  have hj := jacobi hd (F.inverse he.symm)
  rw [F.reduced_trace he] at hj
  exact hj
end Frame


end
end FromAxioms.Hall
