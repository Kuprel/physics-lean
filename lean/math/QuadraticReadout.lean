import math.BilocalTower

/-!
# Reading one-particle geometry and finite colour from a few words

Use the overlaps of a doubled leg against arbitrary two-leg words,
and the norm at the level of two pairs. The only exception for colour
identification is the zero one-particle family.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies SingletMinor
open scoped InnerProductSpace

variable {H K H' E I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}

theorem first_removal (i : I) (z : Fin 2 → I) (p : Slots 0 → I) :
    annihilate t x (twice i) f ⟨1,prepend z p⟩ =
      (⟪x i,x (z 0)⟫_ℂ * ⟪x i,x (z 1)⟫_ℂ) • f ⟨0,p⟩ := by
  have a (e : More 0) : survivor (prepend z p) e = p := by
    funext j
    exact j.1.elim0
  have b : move (k := 0) (0,0) (0,1) = (0,1) := by decide
  have c : move (k := 0) (0,1) (0,1) = (0,0) := by decide
  rw [annihilate,erasePair,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [Fintype.sum_empty,add_zero,a]
  rw [Fin.sum_univ_two,← add_smul]
  rw [closeValue,closeValue,b,c]
  change ((2:ℂ)⁻¹ * (⟪x i,x (z 0)⟫_ℂ * ⟪x i,x (z 1)⟫_ℂ) +
      (2:ℂ)⁻¹ * (⟪x i,x (z 1)⟫_ℂ * ⟪x i,x (z 0)⟫_ℂ)) • f ⟨0,p⟩ = _
  congr 1
  ring

theorem first_pair (s : Realizes t x f) (i : I) (z : Fin 2 → I) :
    ⟪create (twice i) f vac,create z f vac⟫_ℂ = ⟪x i,x (z 0)⟫_ℂ * ⟪x i,x (z 1)⟫_ℂ := by
  have a : tower i 0 = vac := by
    have w : (fun _ : Slots 0 => i) = vac.2 := by funext j; exact j.1.elim0
    rw [tower,w]
    rfl
  have b : ⟪f vac,f vac⟫_ℂ = 1 := by
    rw [← a,tower_inner s]
    simp [pairFactor]
  let p : Slots 0 → I := fun j => j.1.elim0
  change ⟪create (twice i) f vac,f ⟨1,prepend z p⟩⟫_ℂ = _
  have d : ⟪f vac,f ⟨0,p⟩⟫_ℂ = 1 := b
  rw [test _ s,first_removal,inner_smul_right,d,mul_one]

def EqualWords (f : Prep I → K) (g : Prep I → E) :=
  ∀ p q, ⟪f p,f q⟫_ℂ = ⟪g p,g q⟫_ℂ

def LowWords (f : Prep I → K) (g : Prep I → E) :=
  ∀ p q : Prep I, p.1 + q.1 ≤ 4 → ⟪f p,f q⟫_ℂ = ⟪g p,g q⟫_ℂ

theorem EqualWords.low (a : EqualWords f g) : LowWords f g := fun p q _ => a p q

variable (s : Realizes t x f) (r : Realizes u x' g) (a : LowWords f g)

include s r a in
theorem packet_product (i j k : I) :
    ⟪x i,x j⟫_ℂ * ⟪x i,x k⟫_ℂ = ⟪x' i,x' j⟫_ℂ * ⟪x' i,x' k⟫_ℂ := by
  let z : Fin 2 → I := ![j,k]
  exact (first_pair s i z).symm.trans ((a ⟨1,prepend (twice i) vac.2⟩
    ⟨1,prepend z vac.2⟩ (by change 1+1 ≤ 4; decide)).trans (first_pair r i z))

include s r a in
theorem packet_norm (i : I) : ‖x i‖ = ‖x' i‖ := by
  have b := packet_product s r a i i i
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,← sq,← sq,← pow_mul,← pow_mul] at b
  have e : ‖x i‖^(2*2) = ‖x' i‖^(2*2) := by exact_mod_cast b
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 2*2 ≠ 0)).mp e

include s r a in
theorem packet_gram (i j : I) : ⟪x i,x j⟫_ℂ = ⟪x' i,x' j⟫_ℂ := by
  have e : ⟪x i,x i⟫_ℂ = ⟪x' i,x' i⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,packet_norm s r a]
  by_cases h : x i = 0
  · have k : x' i = 0 := inner_self_eq_zero.mp (by rw [← e,h,inner_zero_left])
    rw [h,k,inner_zero_left,inner_zero_left]
  apply mul_left_cancel₀ (show ⟪x i,x i⟫_ℂ ≠ 0 from mt inner_self_eq_zero.mp h)
  rw [packet_product s r a,e]

include s r a in
theorem parameter {i : I} (v : x i ≠ 0) : t = u := by
  have b := a (tower i 2) (tower i 2) (by change 2+2 ≤ 4; decide)
  rw [tower_inner s,tower_inner r,← packet_gram s r a] at b
  have w : ⟪x i,x i⟫_ℂ ≠ 0 := mt inner_self_eq_zero.mp v
  have k := mul_right_cancel₀ (pow_ne_zero _ w) b
  norm_num [pairFactor,Finset.prod_range_succ,Nat.factorial] at k
  exact k

end
end Theory.QuadraticWords
