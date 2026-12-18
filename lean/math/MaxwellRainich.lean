import math.MaxwellTensor

/-!
# Maxwell stress preserves the causal cone

The square of the stress endomorphism is a nonnegative scalar multiple
of the identity. The time component of the energy current has the right
sign in every future causal direction. Consequently the measured energy
is nonnegative and its transport is causal for every observer.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded MaxwellPotential Poynting LightSheets Horizon Matrix

def restSquare (E B : Field) (x : Event) :=
  ((square B x - square E x) / 2)^2 + work E B x ^ 2

variable (E B : Field) (x : Event)

theorem rest_nonneg : 0 ≤ restSquare E B x := add_nonneg (sq_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 2300000 in
/-- The algebraic Rainich identity, with both free indices lowered. -/
theorem rainich :
    tensor E B x * eta * tensor E B x = restSquare E B x • eta := by
  rw [tensor_matrix]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,eta,stress,energy,flow,restSquare,
      square,work,Fin.sum_univ_three,show (1:Fin 3)+1=2 from rfl,show (2:Fin 3)+1=0 from rfl,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;> ring

theorem norm_scale (v : Fin 4 → ℝ) :
    quad eta (tensor E B x *ᵥ v) = restSquare E B x * quad eta v := by
  unfold quad
  nth_rw 1 [← vecMul_transpose]
  rw [← dotProduct_mulVec,tensor_symm,mulVec_mulVec,mulVec_mulVec,rainich,smul_mulVec,
    dotProduct_smul,smul_eq_mul]

def Future (v : Fin 4 → ℝ) : Prop := 0 ≤ v 0 ∧ quad eta v ≤ 0

theorem future_iff (v : Fin 4 → ℝ) :
    Future v ↔ 0 ≤ v 0 ∧ ∑ i : Fin 3, (v i.succ)^2 ≤ v 0 ^ 2 := by
  apply and_congr_right
  intro _
  simp [quad,eta,mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three,
    show (1:Fin 3).succ = 2 from rfl,show (2:Fin 3).succ = 3 from rfl]
  constructor <;> intro h <;> nlinarith

theorem future_dot {u v : Fin 4 → ℝ} (hu : Future u) (hv : Future v) :
    0 ≤ u ⬝ᵥ v := by
  rw [future_iff] at hu hv
  have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 3 => u i.succ) (fun i => v i.succ)).trans
    (mul_le_mul hu.2 hv.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at h
  have bound := (sq_le_sq.mp h).trans_eq (abs_of_nonneg (mul_nonneg hu.1 hv.1))
  rw [dotProduct,Fin.sum_univ_succ]
  linarith [(abs_le.mp bound).1]

theorem row_future : Future (tensor E B x 0) := by
  rw [future_iff]
  refine ⟨energy_nonneg E B x,?_⟩
  simp only [tensor_flow,tensor_energy,neg_sq]
  exact flux_bound E B x

/-- Raising the current's index and reversing its sign changes just
the spatial signs in these coordinates. -/
theorem transport_future {v : Fin 4 → ℝ} (hv : Future v) :
    Future (tensor E B x *ᵥ v) :=
  ⟨future_dot (row_future E B x) hv, by
    rw [norm_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (rest_nonneg E B x) hv.2⟩

theorem dominant {u v : Fin 4 → ℝ} (hu : Future u) (hv : Future v) :
    0 ≤ u ⬝ᵥ (tensor E B x *ᵥ v) :=
  future_dot hu (transport_future E B x hv)

theorem weak_energy {v : Fin 4 → ℝ} (hv : quad eta v ≤ 0) :
    0 ≤ quad (tensor E B x) v := by
  rcases le_total 0 (v 0) with h | h
  · exact dominant E B x (u := v) (v := v) ⟨h,hv⟩ ⟨h,hv⟩
  · have hm : Future (-v) := ⟨neg_nonneg.mpr h, by simpa only [quad,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] using hv⟩
    simpa only [quad,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] using dominant E B x hm hm

theorem null_energy {k : Fin 4 → ℝ} (hk : IsLightRay k) :
    0 ≤ quad (tensor E B x) k := weak_energy E B x (le_of_eq hk)

end
end Theory.Electrodynamics
