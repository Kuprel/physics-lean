import math.EventProtocol

/-!
# When normalized quantum probes can distinguish two rows

A complex table is turned into a family of states by treating the
columns as orthogonal alternatives and conditioning on a nonzero row.
This is an additional choice of measurement protocol. It discards
the total intensity of each row.
-/
namespace Theory.EventGeometry.Protocol
noncomputable section
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false

variable {E I : Type*} [Fintype I]
abbrev Vector (I : Type*) := EuclideanSpace ℂ I

def unit (v : Vector I) := (‖v‖ : ℂ)⁻¹ • v

theorem unit_norm {v : Vector I} (h : v ≠ 0) : ‖unit v‖ = 1 := by
  rw [unit,norm_smul,norm_inv,Complex.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

variable (A : E → I → ℂ)

def row (x : E) : Vector I := WithLp.toLp 2 (A x)
def Active (x : E) := row A x ≠ 0
def state (x : E) := unit (row A x)
def prob (x : E) (v : Vector I) := ‖⟪v,state A x⟫_ℂ‖^2

omit [Fintype I] in
theorem active_iff (x : E) : Active A x ↔ ∃ i, A x i ≠ 0 := by
  simp [Active,ne_eq,funext_iff,row]

theorem prob_eq (x : E) (v : Vector I) :
    prob A x v = ‖⟪v,row A x⟫_ℂ‖^2 / ‖row A x‖^2 := by
  rw [prob,state,unit,inner_smul_right,norm_mul,norm_inv,Complex.norm_of_nonneg (norm_nonneg _),
    mul_pow,inv_pow,div_eq_inv_mul]

theorem prob_range {x : E} (hx : Active A x) {v : Vector I} (hv : ‖v‖ = 1) :
    prob A x v ∈ Set.Icc (0 : ℝ) 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) v (state A x)
  rw [hv,state,unit_norm hx,one_mul] at h
  exact ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) h⟩

variable [DecidableEq I]

def basis (i : I) : Vector I := EuclideanSpace.single i 1

theorem basis_prob (x : E) (i : I) :
    prob A x (basis i) = ‖A x i‖^2 / ∑ j, ‖A x j‖^2 := by
  rw [prob_eq,EuclideanSpace.norm_sq_eq,basis,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

theorem total {x : E} (h : Active A x) : ∑ i, prob A x (basis i) = 1 := by
  simp only [prob,basis,EuclideanSpace.inner_single_left,map_one,one_mul]
  rw [← EuclideanSpace.norm_sq_eq,state,unit_norm h,one_pow]

variable {A} {x y : E}

omit [DecidableEq I] in
theorem same_of_minors (hy : Active A y)
    (h : ∀ i j, minor A x y i j = 0) (hx : Active A x) (v : Vector I) :
    prob A x v = prob A y v := by
  obtain ⟨j,p⟩ := (active_iff A y).mp hy
  let r := A x j / A y j
  have e : row A x = r • row A y := by
    apply PiLp.ext
    intro i
    change A x i = A x j / A y j * A y i
    rw [div_mul_eq_mul_div,eq_div_iff p]
    exact sub_eq_zero.mp (h i j)
  have n : r ≠ 0 := fun a => hx (by rw [e,a,zero_smul])
  rw [prob_eq,prob_eq,e,inner_smul_right,norm_mul,norm_smul,mul_pow,mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr n))]

/-- An explicit detector that cancels the second row. -/
def detector (A : E → I → ℂ) (y : E) (i j : I) : Vector I :=
  EuclideanSpace.single i (conj (A y j)) - EuclideanSpace.single j (conj (A y i))

theorem response (A : E → I → ℂ) (x y : E) (i j : I) :
    ⟪detector A y i j,row A x⟫_ℂ = minor A x y i j := by
  simp only [detector,inner_sub_left,EuclideanSpace.inner_single_left,starRingEnd_self_apply,
    row,minor,mul_comm]

theorem separates {i j : I} (h : minor A x y i j ≠ 0) :
    ∃ v : Vector I, ‖v‖ = 1 ∧ prob A y v = 0 ∧ 0 < prob A x v := by
  let u := detector A y i j
  have m : ⟪u,row A x⟫_ℂ ≠ 0 := (response A x y i j).symm ▸ h
  have nu : u ≠ 0 := fun a => m (by rw [a,inner_zero_left])
  have nx : row A x ≠ 0 := fun a => m (by rw [a,inner_zero_right])
  have z : ⟪u,row A y⟫_ℂ = 0 := by rw [response,minor,mul_comm,sub_self]
  refine ⟨unit u,unit_norm nu,?_,?_⟩
  · rw [prob_eq,unit,inner_smul_left,z,mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
      zero_div]
  · rw [prob_eq,unit,inner_smul_left]
    exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (inv_ne_zero
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nu)))) m)))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nx))

omit [DecidableEq I] in
theorem indistinguishable (hx : Active A x) (hy : Active A y) :
    (∀ v : Vector I, ‖v‖ = 1 → prob A x v = prob A y v) ↔ ∀ i j, minor A x y i j = 0 := by
  classical
  constructor
  · intro h i j
    by_contra a
    obtain ⟨v,hv,e,f⟩ := separates a
    exact f.ne' ((h v hv).trans e)
  · exact fun h v _ => same_of_minors hy h hx v

end
end Theory.EventGeometry.Protocol
