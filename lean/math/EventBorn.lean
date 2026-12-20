import math.EventObservations
import math.GaussianTides

/-!
# Born probabilities realizing finite bilinear differences

A displaced unit Gaussian in the existing Schrödinger representation
encodes each role. Four log probabilities polarize the squared distances
of their displacements. No propagation time is required.
-/

namespace Theory.EventGeometry
noncomputable section
open JacobiEvolution Weyl Weyl.Model WithLp
open scoped InnerProductSpace Real

variable {E : Type*} {m : ℕ}

def Born (P : Table E) : Prop :=
  ∃ (m : ℕ) (a b : E → Packet m), (∀ x, ‖a x‖ = 1) ∧ (∀ x, ‖b x‖ = 1) ∧
    ∀ x y, P x y = ‖⟪a x,b y⟫_ℂ‖^2

namespace Gaussian

def shift (q : Fin m → ℝ) : Phase m := point (toLp 2 q) 0

def state (q : Fin m → ℝ) := (system (Axis m)).W (shift q) (packet m)

theorem unit (q : Fin m → ℝ) : ‖state q‖ = 1 := by simp [state,packet_unit]

theorem shift_sq (a b : Fin m → ℝ) : ‖-shift a + shift b‖^2 = ∑ i, (a i - b i)^2 := by
  rw [prod_norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq]
  simp [shift,point,Real.norm_eq_abs,sq_abs,neg_add_eq_sub,sub_sq_comm]

theorem prob (a b : Fin m → ℝ) :
    ‖⟪state a,state b⟫_ℂ‖^2 = Real.exp (-π * ∑ i, (a i - b i)^2) := by
  let S := system (Axis m)
  change ‖⟪S.W (shift a) (packet m),S.W (shift b) (packet m)⟫_ℂ‖^2 = _
  rw [S.move,S.mul,inner_smul_right,norm_mul,phase_norm,one_mul,packet_gaussian,
    gaussian,Complex.norm_exp,sq,← Real.exp_add,shift_sq]
  simp only [← Complex.ofReal_neg,← Complex.ofReal_ofNat,← Complex.ofReal_div,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  congr 1
  ring

variable {ι : Type*} [Fintype ι] (A B : E → ι → ℝ)

def table (x y : E) := Real.exp (-π * ∑ i, (A x i - B y i)^2)

theorem born : Born (table A B) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,fun x => state (A x ∘ e),fun x => state (B x ∘ e),
    fun _ => unit _,fun _ => unit _,fun x y => ?_⟩
  rw [prob,table,← Equiv.sum_comp e (fun i => (A x i - B y i)^2)]
  rfl

theorem valid : Valid (table A B) := by
  intro x y
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (by simpa using Real.pi_pos.le)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem difference (x y : E) :
    contrast (table A B) x y = ∑ i, (A x i - A y i) * (B x i - B y i) := by
  simp only [contrast,table,Real.log_exp]
  rw [div_eq_iff (by positivity : (2:ℝ)*π ≠ 0)]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Gaussian
end
end Theory.EventGeometry
