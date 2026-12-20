import math.FermionCenter
import math.SlaterGrade
import math.SingleTraceQuotient

/-!
# The particle representing the orthogonalized trace

The single-trace coefficient is fixed by its vacuum pairing. This
determines the normalization of the weighted determinant without a
Gram matrix inversion.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open Submodule CompletedFock
open scoped InnerProductSpace
variable {n p : ℕ}

theorem plural_pair (h : 1 < p) (hp : p ≤ n) {q : Poly (Fin n)} (hq : q ∈ plural n p) :
    ⟪embed q,embed (dual n p)⟫_ℂ = 0 := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨ks,hks,e,rfl⟩ := hq
    cases ks with
    | nil => simp at e; omega
    | cons k ks =>
      have b := hks k (by simp)
      rw [parts_cons]
      exact lower_pair (by omega) (by omega) hp _
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,inner_add_left,a,b,add_zero]
  | smul _ _ _ e => rw [map_smul,inner_smul_left,e,mul_zero]

theorem coefficient (h : 1 < p) (hp : p ≤ n) {c : ℂ}
    (hc : dual n p - c • parts n [p] ∈ plural n p) : c * p = (mass n p : ℂ) := by
  have e := plural_pair h hp hc
  rw [map_sub,inner_sub_left,dual_norm _ (by omega),map_smul,inner_smul_left,single_part,
    single_pair h hp,← mul_assoc,sub_eq_zero] at e
  have f := congrArg (starRingEnd ℂ)
    (mul_right_cancel₀ (inner_self_ne_zero.mpr (sea_vector_ne n)) e.symm)
  simpa using f

def normalized (n p : ℕ) := ((p:ℂ) / (mass n p : ℂ)) • dual n p

theorem normalized_mem (h : 1 < p) (hp : p ≤ n) : normalized n p ∈ relative n :=
  (relative n).smul_mem _ (dual_relative h hp)

theorem normalized_pair (h : 1 < p) (hp : p ≤ n) {q : Poly (Fin n)} (hq : q ∈ plural n p) :
    ⟪embed q,embed (normalized n p)⟫_ℂ = 0 := by
  rw [normalized,map_smul,inner_smul_right,plural_pair h hp hq,mul_zero]

theorem normalized_norm (hn : 0 < n) (h : 0 < p) :
    ⟪embed (normalized n p),embed (normalized n p)⟫_ℂ =
    ((p:ℂ)^2 / (mass n p : ℂ)) * ⟪embed (sea n),embed (sea n)⟫_ℂ := by
  have hm := Complex.ofReal_ne_zero.mpr (mass_pos hn h).ne'
  rw [normalized,map_smul,inner_smul_left,inner_smul_right,dual_norm _ h,map_div₀,
    Complex.conj_ofReal,map_natCast]
  field_simp

theorem subtraction [NeZero n] (h : 1 < p) (hp : p ≤ n) :
    parts n [p] - normalized n p ∈ plural n p := by
  obtain ⟨c,hc⟩ := quotient (graded_span (dual_relative h hp) (dual_grade n p))
  have hm := Complex.ofReal_ne_zero.mpr (mass_pos (n:=n) (p:=p) (by omega) (by omega)).ne'
  have eq : ((p:ℂ) / (mass n p : ℂ)) * c = 1 := by
    rw [div_mul_eq_mul_div,mul_comm,coefficient h hp hc,div_self hm]
  have e := (plural _ _).smul_mem ((p:ℂ) / (mass n p : ℂ)) hc
  rw [smul_sub,smul_smul,eq,one_smul] at e
  simpa only [normalized,neg_sub] using (plural _ _).neg_mem e

end
end Theory.MatrixOscillator.Slater
