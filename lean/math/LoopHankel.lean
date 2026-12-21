import math.LoopBounds

/-!
# Higher finite differences of a reflection-positive sequence

A nonnegative quadratic form at both integer and half-integer
reflection planes makes every exponentially rescaled sequence have
nonnegative fourth differences. Only three path heights are used.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Real

def Hankel (L : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ (p k : ℕ) (u : Fin k → ℕ), p ≤ 1 → (∀ j, 2*u j+p ≤ L) →
    ∀ a : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, a i*a j * v (u j+(p+u i))

def tilt (v : ℕ → ℝ) (b c : ℝ) (j : ℕ) := exp (b + c*j) * v j

def Fourth (L : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ n, n+4 ≤ L →
    0 ≤ v (n+4) - 4*v (n+3) + 6*v (n+2) - 4*v (n+1) + v n

variable {L : ℕ} {v : ℕ → ℝ}

theorem Hankel.tilted (h : Hankel L v) (b c : ℝ) : Hankel L (tilt v b c) := by
  intro p k u s t a
  have r := mul_nonneg (exp_pos (b+c*p)).le (h p k u s t (fun i => exp (c * u i) * a i))
  refine r.trans_eq ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have d : exp (b+c*((u j+(p+u i):ℕ):ℝ)) =
      exp (b+c*p)*exp (c*u i)*exp (c*u j) := by
    rw [← exp_add,← exp_add]
    congr 1
    push_cast
    ring
  rw [tilt,d]
  ring

theorem Hankel.fourth (h : Hankel L v) : Fourth L v := by
  intro n e
  obtain ⟨p,m,r,s⟩ : ∃ p m : ℕ, p ≤ 1 ∧ n = m+m+p := ⟨n%2,n/2,by omega,by omega⟩
  let u : Fin 3 → ℕ := ![m,m+1,m+2]
  have a : ∀ j, 2*u j+p ≤ L := by
    intro j
    fin_cases j <;> simp [u] <;> omega
  have t := h p _ u r a ![1,-2,1]
  simp [Fin.sum_univ_three,u] at t
  rw [show m+(p+m)=n by omega,show m+1+(p+m)=n+1 by omega,
    show m+2+(p+m)=n+2 by omega,show m+(p+(m+1))=n+1 by omega,
    show m+1+(p+(m+1))=n+2 by omega,show m+2+(p+(m+1))=n+3 by omega,
    show m+(p+(m+2))=n+2 by omega,show m+1+(p+(m+2))=n+3 by omega,
    show m+2+(p+(m+2))=n+4 by omega] at t
  linarith only [t]

end
end Theory.LoopBounds
