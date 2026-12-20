import math.CylinderSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Absolute convergence and exact resummation on the cylinder

For complex x and y in the open disk the product of two binomial series
can be regrouped into angular and radial levels. The permutation of
individual terms is explicit, so no order of summation is prescribed.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open Finset

abbrev Monomials := Σ ab : ℕ × ℕ, Fin (min ab.1 ab.2 + 1)
abbrev Characters := Σ nl : ℕ × ℕ, Fin (nl.2+1)

def regroup : Characters ≃ Monomials where
  toFun := fun ⟨⟨n,l⟩,i⟩ => ⟨(n+i,n+(l-i)), ⟨n, by dsimp; omega⟩⟩
  invFun := fun ⟨⟨a,b⟩,n⟩ => ⟨(n,a+b-2*n), ⟨a-n, by dsimp; omega⟩⟩
  left_inv := by
    rintro ⟨⟨n,l⟩,i⟩
    apply Sigma.ext
    · apply Prod.ext
      · rfl
      · dsimp; omega
    · apply (Fin.heq_ext_iff (by dsimp; omega)).mpr
      dsimp
      omega
  right_inv := by
    rintro ⟨⟨a,b⟩,n⟩
    apply Sigma.ext
    · apply Prod.ext <;> dsimp <;> omega
    · apply (Fin.heq_ext_iff (by dsimp; omega)).mpr
      rfl

variable {x y : ℂ}

private theorem tensor_sum {f g : ℕ → ℂ} {a b : ℂ} (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun q : ℕ × ℕ => f q.1 * g q.2) (a*b) :=
  h.mul k (summable_mul_of_summable_norm (f := f) (g := g) h.summable.norm k.summable.norm)

theorem kernel_product (p : ℕ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (fun ab : ℕ × ℕ => (raw p ab.1 ab.2:ℂ) * x^ab.1 * y^ab.2)
      (((p:ℂ)+1) / ((1-x)*(1-y))^(p+2)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (r := x) (p+1) hx
  have k := hasSum_choose_mul_geometric_of_norm_lt_one (r := y) (p+1) hy
  rw [show ((p:ℂ)+1) / ((1-x)*(1-y))^(p+2) =
    (p+1) * (1/(1-x)^(p+2) * (1/(1-y)^(p+2))) by
      rw [mul_pow, div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]]
  refine ((tensor_sum h k).mul_left ((p:ℂ)+1)).congr_fun ?_
  intro ab
  simp only [raw, bin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

def monomial (p : ℕ) (x y : ℂ) (t : Monomials) :=
  (level p t.2 (t.1.1+t.1.2-2*t.2):ℂ) * x^t.1.1 * y^t.1.2

theorem monomial_fiber (p a b : ℕ) (x y : ℂ) :
    HasSum (fun n : Fin (min a b+1) => monomial p x y ⟨(a,b), n⟩)
      ((raw p a b:ℂ) * x^a * y^b) := by
  convert! hasSum_fintype _ using 1
  dsimp only [monomial]
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, ← Finset.sum_range
    (fun n => level p n (a+b-2*n)), raw_diagonal]

private theorem split_absolute {δ : ℕ × ℕ → Type} {f : Sigma δ → ℂ}
    {g : ℕ × ℕ → ℂ} {z : ℂ} (h : HasSum g z)
    (hs : ∀ b, HasSum (fun c => f ⟨b,c⟩) (g b))
    (hn : ∀ b, HasSum (fun c => ‖f ⟨b,c⟩‖) ‖g b‖) : HasSum f z := by
  have hu : Summable f := by
    apply Summable.of_norm
    exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun b => (hn b).summable, h.summable.norm.congr fun b => (hn b).tsum_eq.symm⟩
  have he := (hu.hasSum.sigma hs).unique h
  rw [← he]
  exact hu.hasSum

theorem monomial_sum (p : ℕ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (monomial p x y) (((p:ℂ)+1) / ((1-x)*(1-y))^(p+2)) := by
  refine split_absolute (kernel_product p hx hy) (fun ab => monomial_fiber p ab.1 ab.2 x y) ?_
  rintro ⟨a,b⟩
  convert! hasSum_fintype _ using 1
  dsimp only [monomial]
  simp only [norm_mul, Complex.norm_natCast, norm_pow]
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, ← Finset.sum_range
    (fun n => level p n (a+b-2*n)), raw_diagonal]

/-- The homogeneous three-sphere character, with no removable singularities. -/
def character (l : ℕ) (x y : ℂ) := ∑ i : Fin (l+1), x^(i:ℕ) * y^(l-i.val)

theorem regroup_apply (p n l : ℕ) (x y : ℂ) (i : Fin (l+1)) :
    monomial p x y (regroup ⟨(n,l),i⟩) =
      (level p n l:ℂ) * (x*y)^n * (x^(i:ℕ) * y^(l-i.val)) := by
  dsimp [regroup, monomial]
  rw [show n+i.val+(n+(l-i.val))-2*n = l by omega, mul_pow, pow_add, pow_add]
  ring

theorem kernel_series (p : ℕ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (fun q : ℕ × ℕ => (level p q.1 q.2:ℂ) * (x*y)^q.1 * character q.2 x y)
      (((p:ℂ)+1) / ((1-x)*(1-y))^(p+2)) := by
  refine (regroup.hasSum_iff.mpr (monomial_sum p hx hy)).sigma ?_
  rintro ⟨n,l⟩
  simp only [Function.comp_apply, regroup_apply, character, mul_sum]
  exact hasSum_fintype _

end
end Theory.Cylinder
