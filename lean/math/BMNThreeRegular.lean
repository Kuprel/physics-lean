import math.BMNThreeModel
import math.BMNThreeTrial

/-!
# A real energy near the common cubic prediction in every scheme
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Filter Topology FullTrace

namespace Model

variable {J n : ℕ} (H : Model J)

def vector (n : ℕ) (t : ℝ) := trial J n t + t^2 • H.adjust (angle J n)

def center (J n : ℕ) (t : ℝ) :=
  eigen (angle J n) + t*shift J (angle J n) + t^2*liftEnergy J (angle J n)

def difference (n : ℕ) (t : ℝ) := H.regular t - center J n t • (1 : Operator J)

def remainder (n : ℕ) (t : ℝ) :=
  let x := angle J n
  second J *ᵥ H.adjust x - shift J x • H.adjust x +
    H.cubicMatrix *ᵥ correction J x - liftEnergy J x • correction J x +
    t • (H.cubicMatrix *ᵥ H.adjust x - liftEnergy J x • H.adjust x) +
    H.higher t *ᵥ H.vector n t

theorem vector_cont (n : ℕ) : Continuous (H.vector n) := by
  unfold vector trial
  fun_prop

theorem remainder_cont (n : ℕ) : Continuous (H.remainder n) := by
  unfold remainder
  exact Continuous.add (by fun_prop) (H.cont.matrix_mulVec (H.vector_cont n))

theorem difference_cont (n : ℕ) : Continuous (H.difference n) := by
  unfold difference center
  exact H.regular_cont.sub (by fun_prop)

theorem difference_even {u : Line J} (hu : EvenLine u) (n : ℕ) (t : ℝ) :
    EvenLine (H.difference n t *ᵥ u) := by
  rw [difference,sub_mulVec,smul_mulVec,one_mulVec]
  exact even_sub (H.regular_even hu t) (hu.smul _)

theorem regular_residual (hJ : 2 ≤ J) (n : ℕ) (t : ℝ) :
    H.difference n t *ᵥ H.vector n t = t^3 • H.remainder n t := by
  have l := cancellation hJ n
  have m := H.adjust_eq hJ n
  dsimp only at l m
  rw [← eq_sub_iff_add_eq] at l
  rw [← eq_sub_iff_add_eq,← eq_sub_iff_add_eq] at m
  simp only [difference,regular,center,vector,trial,remainder,sub_mulVec,add_mulVec,
    smul_mulVec,mulVec_add,mulVec_smul,one_mulVec,length_eigen hJ,l,m]
  module

theorem near (hJ : 2 ≤ J) (h : 2*n ≤ J) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ∃ b, OnLine (H.total t) b ∧
      |b-forecast J n t| ≤ C*|t|^4 := by
  have a := line_enclosure hJ (⟨n,by omega⟩ : Index J)
    (H.difference_cont n) (H.vector_cont n) (H.remainder_cont n)
    (continuous_id.pow 3) (by simp [difference,regular,center]) (by simp)
    (by simp [vector,trial]) (fun t => (trial_even J n t).add ((H.adjust_even _).smul _))
    (fun t _ hu => H.difference_even hu _ t) (H.regular_residual hJ n)
  obtain ⟨C,k⟩ := a
  refine ⟨C,?_⟩
  filter_upwards [k] with t ht
  obtain ⟨q,⟨u,nu,hu,e⟩,b⟩ := ht
  refine ⟨forecast J n t + t*q,⟨u,nu,hu,?_⟩,?_⟩
  · rw [difference,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_iff_eq_add] at e
    rw [total,smul_mulVec,e]
    unfold forecast prediction center
    module
  change |q| ≤ C*|t^3| at b
  rw [add_sub_cancel_left,abs_mul]
  rw [abs_pow] at b
  exact (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans_eq (by ring)

end Model

end
end Theory.PlaneWave.ThreeLoop
