import FromAxioms.MassRephasing

/-!
# A phase convention covering all three-family unitary matrices

Make the first row and column real and nonnegative. A mass-label
permutation places a zero at the corner whenever one exists. This
avoids dividing by a vanishing mixing angle.
-/
namespace FromAxioms.QuarkConvention
noncomputable section
open Matrix YukawaSpectrum MassRephasing
open scoped ComplexConjugate
abbrev CKM := Mat 3
abbrev Index := Fin 3

def adjust (z : ℂ) := if z = 0 then 1 else conj z / (‖z‖ : ℂ)

theorem unit (z : ℂ) : ‖adjust z‖ = 1 := by
  by_cases h : z = 0
  · simp [h,adjust]
  · simp [adjust,h]

theorem align (z : ℂ) : z * adjust z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h]
  rw [adjust,if_neg h,← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀]
  exact_mod_cast norm_ne_zero_iff.mpr h

structure Front (V : CKM) : Prop where
  top : ∀ i, V 0 i = (‖V 0 i‖ : ℂ)
  side : ∀ i, V i 0 = (‖V i 0‖ : ℂ)

theorem convention (V : CKM) :
    ∃ p q, Phases p ∧ Phases q ∧ Front (change V p q) := by
  let q (j : Index) := adjust (V 0 j)
  let p (i : Index) := if i = 0 then 1 else adjust (V i 0 * q 0)
  have hp : Phases p := by intro i; unfold p; split <;> simp [unit]
  have hq : Phases q := fun j => unit _
  have normed (i j : Index) : ‖change V p q i j‖ = ‖V i j‖ := by
    rw [entry,norm_mul,norm_mul,hp i,hq j,one_mul,mul_one]
  refine ⟨p,q,hp,hq,fun j => ?_,fun i => ?_⟩
  · rw [normed,entry,show p 0 = 1 by simp [p],one_mul]
    exact align _
  · rw [normed,entry]
    by_cases hi : i = 0
    · subst i
      rw [show p 0 = 1 by simp [p],one_mul]
      exact align _
    rw [mul_assoc,mul_comm (p i),show p i = _ from if_neg hi,align,norm_mul,hq 0,mul_one]

theorem select (V : CKM) (hu : Vᴴ * V = 1) :
    ∃ σ τ : Equiv.Perm Index, ∃ p q, Phases p ∧ Phases q ∧
      let W := change (V.submatrix σ τ) p q
      Wᴴ * W = 1 ∧ Front W ∧ (W 0 0 = 0 ∨ ∀ i j, W i j ≠ 0) := by
  obtain ⟨i,j,hij⟩ : ∃ i j, V i j = 0 ∨ ∀ a b, V a b ≠ 0 := by
    by_cases h : ∀ a b, V a b ≠ 0
    · exact ⟨0,0,.inr h⟩
    push Not at h
    obtain ⟨i,j,h⟩ := h
    exact ⟨i,j,.inl h⟩
  let σ := Equiv.swap (0 : Index) i
  let τ := Equiv.swap (0 : Index) j
  obtain ⟨p,q,hp,hq,hf⟩ := convention (V.submatrix σ τ)
  refine ⟨σ,τ,p,q,hp,hq,preserves ?_ hp hq,hf,?_⟩
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,hu,submatrix_one_equiv]
  · rcases hij with h | h
    · left
      simp [entry,σ,τ,h]
    · right
      intro a b
      rw [entry,submatrix_apply]
      exact mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mp (by rw [hp a];norm_num)) (h _ _))
        (norm_ne_zero_iff.mp (by rw [hq b];norm_num))

theorem determinant {V : CKM} (hu : Vᴴ * V = 1) : ‖V.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (det_of_mem_unitary (mem_unitaryGroup_iff'.mpr hu))

theorem minors {V : CKM} (hu : Vᴴ * V = 1) : V.adjugate = V.det • Vᴴ := by
  calc
    _ = Vᴴ * (V * V.adjugate) := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
    _ = _ := by rw [mul_adjugate,Matrix.mul_smul,Matrix.mul_one]

variable {V : CKM}

theorem Front.top_real (h : Front V) (j : Index) : star (V 0 j) = V 0 j := by
  rw [h.top j,Complex.star_def,Complex.conj_ofReal]

theorem Front.side_real (h : Front V) (i : Index) : star (V i 0) = V i 0 := by
  rw [h.side i,Complex.star_def,Complex.conj_ofReal]

theorem spheres (hu : Vᴴ * V = 1) :
    ‖V 0 0‖^2 + ‖V 0 1‖^2 + ‖V 0 2‖^2 = 1 ∧
    ‖V 0 0‖^2 + ‖V 1 0‖^2 + ‖V 2 0‖^2 = 1 := by
  have ht := congrArg (fun M : CKM => M 0 0) (mul_eq_one_comm.mp hu)
  have hs := congrArg (fun M : CKM => M 0 0) hu
  simp only [Matrix.mul_apply,Fin.sum_univ_three,conjTranspose_apply,one_apply_eq,
    Complex.star_def,mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq] at ht hs
  exact ⟨by exact_mod_cast ht,by exact_mod_cast hs⟩

def weight (V : CKM) := V 0 1 ^ 2 + V 0 2 ^ 2

theorem regular (hu : Vᴴ * V = 1) (hf : Front V)
    (h : V 0 0 = 0 ∨ ∀ i j, V i j ≠ 0) : weight V ≠ 0 := by
  have ht : 0 < ‖V 0 1‖ ^ 2 + ‖V 0 2‖ ^ 2 := by
    rcases h with hz|hn
    · have h₀ := (spheres hu).1
      rw [hz,norm_zero] at h₀
      linarith
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr (hn 0 1))) (sq_nonneg _)
  rw [weight,hf.top 1,hf.top 2]
  exact_mod_cast ht.ne'

end
end FromAxioms.QuarkConvention
