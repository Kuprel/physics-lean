import math.OverlapBands

/-!
# A dimension bound by counting disjoint spectral intervals
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {F : ℝ → ℝ}
variable {a b c θ p q t H X : ℝ}

theorem bottom (D : Spectrum ι F) (u : 0 ≤ a) (v : 0 ≤ t) (h : F a < t^a) :
    ∃ j, D.Q j < t := by
  by_contra! k
  apply h.not_ge
  calc
    _ = (∑ j, ∑ i, D.W i j * D.P i)*t^a := by rw [D.mass,one_mul]
    _ ≤ F a := by
      rw [D.reads,sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.self_le_rpow_of_le_one (D.lo i) (D.hi i) (sub_le_self 1 u))
          (Real.rpow_le_rpow v (k j) u) (by positivity) (Real.rpow_nonneg (D.lo i) _)) (D.nz i j)

theorem top (D : Spectrum ι F) (h : (Fintype.card ι:ℝ)*H < 1) :
    ∃ j, H < D.Q j := by
  by_contra! k
  have g := sum_le_sum (s:=univ) (fun j _ => k j)
  rw [D.total,sum_const,card_univ,nsmul_eq_mul] at g
  exact h.not_ge g

theorem count {κ : Type*} [Fintype κ] (Q : ι → ℝ)
    {A B : κ → ℝ} (y : ∀ i, ∃ j, A i < Q j ∧ Q j < B i)
    (sep : ∀ i k, i ≠ k → B i ≤ A k ∨ B k ≤ A i)
    (r : t ≤ H) (lo : ∀ i, t ≤ A i) (hi : ∀ i, B i ≤ H)
    (p : ∃ j, Q j < t) (q : ∃ j, H < Q j) :
    Fintype.card κ + 2 ≤ Fintype.card ι := by
  choose J a b using y
  obtain ⟨l,c⟩ := p
  obtain ⟨u,d⟩ := q
  have e : Function.Injective J := by
    intro i k h
    by_contra n
    rcases sep i k n with v|v
    · exact ((b i).trans_le v).not_ge (h.symm ▸ (a k).le)
    exact ((b k).trans_le v).not_ge (h ▸ (a i).le)
  have ne : l ≠ u := fun h => (c.trans_le r).not_ge (h.symm ▸ d.le)
  have w : l ∉ univ.image J := by
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact c.not_ge ((lo i).trans (a i).le)
  have z : u ∉ univ.image J := by
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact d.not_ge ((b i).le.trans (hi i))
  have o := card_le_univ (insert l (insert u (univ.image J)))
  rw [card_insert_of_notMem (by simpa only [mem_insert, not_or] using And.intro ne w),
    card_insert_of_notMem z,card_image_of_injective _ e,card_univ] at o
  exact o

end
end Theory.OverlapDimension.Bands
