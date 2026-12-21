import math.OverlapRange

/-!
# Commuting qubits from a vanishing Gram determinant

If the first variance is positive the fourth moment of the two
nodes is exactly one. If it vanishes, use one shared component and
one additional component in the second state.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder

def binary (f u v : ℝ) :=
  ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X*Y = Y*X ∧ possible X Y f u v

theorem of_two {P Q : Fin 2 → ℝ}
    (p : ∀ i, 0 ≤ P i) (q : ∀ i, 0 ≤ Q i) (k : P 0 + P 1 = 1) (l : Q 0 + Q 1 = 1)
    (a : √(P 0)*√(Q 0)+√(P 1)*√(Q 1) = f)
    (b : P 0^(3/4:ℝ)*Q 0^(1/4:ℝ)+P 1^(3/4:ℝ)*Q 1^(1/4:ℝ) = u)
    (c : Q 0^(3/4:ℝ)*P 0^(1/4:ℝ)+Q 1^(3/4:ℝ)*P 1^(1/4:ℝ) = v) : binary f u v := by
  have m {A : Fin 2 → ℝ} (h : A 0 + A 1 = 1) : (diagR A).trace = 1 := by
    rw [diagR,trace_diagonal,← Complex.ofReal_sum,Fin.sum_univ_two,h,Complex.ofReal_one]
  refine ⟨diagR P,diagR Q,?_,Matrix.PosSemidef.diagonal (fun i =>
    Complex.nonneg_iff.mpr ⟨p i,rfl⟩),Matrix.PosSemidef.diagonal
    (fun i => Complex.nonneg_iff.mpr ⟨q i,rfl⟩),m k,m l,?_,?_,?_⟩
  · simp only [diagR,diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  · rw [quantumAffinity,diagonal_product,Fin.sum_univ_two]
    exact a
  · rw [diagonal_reading,directed,Fin.sum_univ_two,show 1-(3/4:ℝ)=1/4 by norm_num,
      one_mul,one_mul,b]
  rw [diagonal_reading,directed,Fin.sum_univ_two,show 1-(3/4:ℝ)=1/4 by norm_num,
    one_mul,one_mul,c]

theorem nodes_binary (m : TwoNodes f u v w d e) (k : nodes w d e 4 = 1) : binary f u v := by
  obtain ⟨x,y,p,q,h,i,j,_⟩ := m
  have z := x.trans y
  have r := sub_nonneg.mpr q
  let P : Fin 2 → ℝ := ![w,1-w]
  let Q : Fin 2 → ℝ := ![w*d^4,(1-w)*e^4]
  obtain ⟨a,b,c⟩ := coordinate p x
  obtain ⟨l,s,t⟩ := coordinate r z
  refine of_two (P:=P) (Q:=Q) (fun n => ?_) (fun n => ?_) (by simp [P]) k ?_ ?_ ?_
  · fin_cases n
    · exact p
    exact r
  · fin_cases n
    · exact mul_nonneg p (by positivity)
    exact mul_nonneg r (by positivity)
  · rw [show √(P 0)*√(Q 0) = w*d^2 from a,show √(P 1)*√(Q 1) = (1-w)*e^2 from l]
    exact i
  · have m := congrArg₂ (· + ·) b s
    exact m.trans (by simpa only [nodes,pow_one] using h)
  exact (congrArg₂ (· + ·) c t).trans j

theorem single_binary (h : Allowed f u v) (k : u^2 = f) : binary f u v := by
  have b := h.gram
  rw [k,sub_self,zero_mul] at b
  have a : v = u*f := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))
  have m : 0 ≤ 1-u^4 := by
    rw [show u^4 = (u^2)^2 by ring,k]
    exact sub_nonneg.mpr (pow_le_one₀ h.f_nn h.f_le)
  have n := h.u_nn
  let P : Fin 2 → ℝ := ![1,0]
  let Q : Fin 2 → ℝ := ![1*u^4,1-u^4]
  obtain ⟨r,s,t⟩ := coordinate zero_le_one n
  refine of_two (P:=P) (Q:=Q) (fun i => ?_) (fun i => ?_) (by norm_num [P]) (by simp [Q])
    ?_ ?_ ?_
  · fin_cases i <;> norm_num [P]
  · fin_cases i
    · change 0 ≤ 1*u^4; positivity
    exact m
  · rw [show P 1 = 0 from rfl,Real.sqrt_zero,zero_mul,add_zero]
    exact r.trans ((one_mul _).trans k)
  · rw [show P 1 = 0 from rfl,Real.zero_rpow (by norm_num),zero_mul,add_zero]
    exact s.trans (one_mul _)
  rw [show P 1 = 0 from rfl,Real.zero_rpow (by norm_num),mul_zero,add_zero]
  exact t.trans (by rw [a,← k]; ring)

end
end Theory.OverlapDimension
