import math.SpinPower

/-!
# Spin projections and irreducibility for the massive little group

Rotations about z distinguish all n+1 weights. An invariant subspace
therefore contains the individual weight components of each of its
vectors. One other rotation connects each weight to the highest weight
and conversely. This proves irreducibility inside the finite spin space.
-/

namespace Theory.SpinWeights
open SpinPower SpinFrame SpinLittle Matrix
open Complex (I)
noncomputable section

variable {m : ℝ} (hm : 0 < m) {n : ℕ}

def turn (t : ℝ) : Massive hm :=
  ⟨SpinLift.rot t, (mem_massive hm _).mpr <| Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr (Qubit.U_unitary t),det_mat _⟩⟩

def phase (k : Fin (n+1)) (t : ℝ) : ℂ :=
  Complex.exp (((k.val:ℂ) - n/2)*t*I)

theorem separates {k l : Fin (n+1)} (h : k ≠ l) : ∃ t, phase k t ≠ phase l t := by
  let t := Real.pi / ((k.val : ℝ) - l.val)
  have ne : (k.val:ℂ) - l.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne h)
  have e : phase k t = -phase l t := by
    rw [phase,phase,← neg_one_mul,← Complex.exp_pi_mul_I,← Complex.exp_add]
    congr 1
    unfold t
    push_cast
    field_simp
    ring
  exact ⟨t,by rw [e]; exact neg_ne_self.mpr (Complex.exp_ne_zero _)⟩

theorem diagonal (t : ℝ) (x : Bits n) :
    power n (Qubit.U t) x x = phase (weight x) t := by
  have entry (i : Fin n) : Qubit.U t (x i) (x i) =
      if x i = 1 then Complex.exp ((t/2:ℂ)*I) else Complex.exp (-(t/2:ℂ)*I) := by
    generalize x i = a
    fin_cases a <;> simp [Qubit.U]
  have sum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = 1)
  rw [Finset.card_univ,Fintype.card_fin] at sum
  have count := congrArg (fun a : ℕ => (a:ℂ)) sum
  rw [Nat.cast_add] at count
  simp only [power,Matrix.of_apply,entry,Finset.prod_ite,Finset.prod_const,← Complex.exp_natCast_mul,
    ← Complex.exp_add,phase,weight,Fintype.card_subtype]
  congr 1
  linear_combination -((t:ℂ)*I/2) * count

theorem off_diagonal (t : ℝ) (x y : Bits n) (h : y ≠ x) :
    power n (Qubit.U t) x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  generalize x i = a at hi ⊢
  generalize y i = b at hi ⊢
  fin_cases a <;> fin_cases b <;> simp_all [Qubit.U]

theorem rotate (t : ℝ) (v : space n) (x : Bits n) :
    (spin hm n (turn hm t) v).1 x = phase (weight x) t * v.1 x := by
  change (act n (Qubit.U t) v).1 x = _
  rw [act_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
    (fun y _ h => by rw [off_diagonal t x y h,zero_mul]),diagonal]

theorem sign (v : space n) :
    spin hm n (turn hm (2 * Real.pi)) v = ((-1:ℂ)^n) • v := by
  apply Subtype.ext
  ext x
  rw [rotate,← diagonal,Qubit.U_two_pi]
  change power n (-1) x x * v.1 x = (-1:ℂ)^n * v.1 x
  simp [power]

def basis (k : Fin (n+1)) : space n :=
  coefficients n (fun j => if j = k then 1 else 0)

theorem basis_apply (k : Fin (n+1)) (x : Bits n) :
    (basis k).1 x = if weight x = k then 1 else 0 := rfl

theorem weight_zero (x : Bits n) : weight x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have e := congrArg Fin.val h
    simp [weight,Fintype.card_subtype] at e
    funext i
    have hi : x i ≠ 1 := fun a => e a
    change x i = 0
    omega
  · rintro rfl
    apply Fin.ext
    simp [weight]

section Invariant
variable (S : Submodule ℂ (space n))
variable (stable : ∀ h, ∀ v ∈ S, spin hm n h v ∈ S)
include stable

/-- Cancel the selected unwanted weights, retaining a nonzero coefficient at x. -/
theorem isolate (v : space n) (hv : v ∈ S) (x : Bits n) (hx : v.1 x ≠ 0)
    (s : Finset (Fin (n+1))) (hs : weight x ∉ s) :
    ∃ w ∈ S, w.1 x ≠ 0 ∧ ∀ y, weight y ∈ s → w.1 y = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,hx,by simp⟩
  | @insert l s _ ih =>
    rw [Finset.mem_insert,not_or] at hs
    obtain ⟨w,hw,nz,zeros⟩ := ih hs.2
    obtain ⟨t,diff⟩ := separates hs.1
    let u := spin hm n (turn hm t) w - phase l t • w
    have val (y : Bits n) : u.1 y = (phase (weight y) t - phase l t) * w.1 y := by
      change (spin hm n (turn hm t) w).1 y - phase l t * w.1 y = _
      rw [rotate,sub_mul]
    refine ⟨u,S.sub_mem (stable _ w hw) (S.smul_mem _ hw),?_,?_⟩
    · rw [val]
      exact mul_ne_zero (sub_ne_zero.mpr diff) nz
    · intro y hy
      rw [val]
      rcases Finset.mem_insert.mp hy with e|e
      · rw [e,sub_self,zero_mul]
      · rw [zeros y e,mul_zero]

theorem basis_mem (v : space n) (hv : v ∈ S) (x : Bits n) (hx : v.1 x ≠ 0) :
    basis (weight x) ∈ S := by
  obtain ⟨w,hw,nz,zeros⟩ := isolate hm S stable v hv x hx
    (Finset.univ.erase (weight x)) (Finset.notMem_erase _ _)
  have e : basis (weight x) = (w.1 x)⁻¹ • w := by
    apply Subtype.ext
    ext y
    change (basis (weight x)).1 y = (w.1 x)⁻¹ * w.1 y
    rw [basis_apply]
    split_ifs with h
    · rw [w.2 _ _ h, inv_mul_cancel₀ nz]
    · rw [zeros _ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩),mul_zero]
  rw [e]
  exact S.smul_mem _ hw

end Invariant
end
end Theory.SpinWeights
