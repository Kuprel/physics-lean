import math.BMNFourContact

/-!
# The propagating part of the interaction is a fourth power
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Real Comparison FullTrace Matrix
variable {J p : ℕ}

theorem four_jump (hJ : 3 ≤ J) (n : ℕ) (hp : p ≤ J) :
    reflected 4 (cosine J n) p =
      cos ((2*(p:ℝ)+1)*angle J n) - cos ((2*(p:ℝ)+1)*angle J n-4*(2*angle J n)) := by
  have h : mirror p 4 ≤ J := by unfold mirror; split <;> omega
  rw [reflected,cosine_at n hp,cosine_at n h,mirror]
  split
  · rename_i a
    rw [Nat.cast_sub a,Nat.cast_ofNat]
    congr 2
    ring
  rename_i a
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one,
    show (2*((4:ℝ)-p-1)+1)*angle J n = -((2*p+1)*angle J n-4*(2*angle J n)) by ring,cos_neg]

theorem four_pair (hJ : 3 ≤ J) (n : ℕ) (hp : p ≤ J) :
    reflected 4 (cosine J n) p + reflected 4 (cosine J n) (J-p) =
      2*(1-cos (4*(2*angle J n)))*cos ((2*(p:ℝ)+1)*angle J n) := by
  rw [four_jump hJ n hp,four_jump hJ n (Nat.sub_le J p),Nat.cast_sub hp,
    show (2*((J:ℝ)-p)+1)*angle J n = n*(2*π)-(2*p+1)*angle J n by
      linear_combination 2*nodes J n,sub_sub,cos_nat_mul_two_pi_sub,cos_nat_mul_two_pi_sub,
    cos_sub,cos_add]
  ring

theorem symbol (a : ℝ) :
    -1120*(2*(1-cos (2*a))) + 560*(2*(1-cos (2*(2*a)))) -
    160*(2*(1-cos (3*(2*a)))) + 20*(2*(1-cos (4*(2*a)))) = -5*eigen a^4/64 := by
  rw [show 4*(2*a)=2*(2*(2*a)) by ring,cos_two_mul (2*(2*a)),cos_three_mul,
    cos_two_mul (2*a),cos_two_mul_eq_one_sub,eigen]
  ring

def travelBoth (J p : ℕ) : Line J →ₗ[ℝ] ℝ where
  toFun u := long u p + long u (J-p)
  map_add' u v := by simp only [long,reflected,read_add]; ring
  map_smul' a u := by simp only [long,reflected,read_scale,RingHom.id_apply,smul_eq_mul]; ring

theorem long_cosine (hJ : 3 ≤ J) (n : ℕ) (hp : p ≤ J) :
    travelBoth J p (cosine J n) = -5*eigen (angle J n)^4/64 * read (cosine J n) p := by
  have j : 2 ≤ J := by omega
  have u := reflected_pair j n hp (by decide : 1 ≤ 3)
  have v := reflected_pair j n hp (by decide : 2 ≤ 3)
  have w := reflected_pair j n hp (by decide : 3 ≤ 3)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at u v w
  rw [cosine_at n hp,← symbol]
  change long (cosine J n) p + long (cosine J n) (J-p) = _
  unfold long
  linear_combination -1120*u + 560*v - 160*w + 20*four_pair hJ n hp

def fourthPower (J : ℕ) := (-5/64:ℝ) • (first J * (first J * (first J * first J)))

theorem long_mode (hJ : 3 ≤ J) (n : ℕ) (hp : p ≤ J) :
    travelBoth J p (mode J n) = read (fourthPower J *ᵥ mode J n) p := by
  simp only [fourthPower,smul_mulVec,← mulVec_mulVec,mode_eigen (by omega : 2 ≤ J),mulVec_smul]
  rw [mode,map_smul,long_cosine hJ n hp]
  simp only [read_scale,smul_eq_mul]
  ring

theorem long_action (hJ : 3 ≤ J) {u : Line J} (hu : EvenLine u) (hp : p ≤ J) :
    long u p + long u (J-p) = read (fourthPower J *ᵥ u) p := by
  change travelBoth J p u = _
  rw [← complete (by omega : 2 ≤ J) hu,assembled,map_sum,mulVec_sum,read_at _ hp,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,long_mode hJ _ hp,mulVec_smul,Pi.smul_apply,read_at _ hp]

end
end Theory.PlaneWave.FourLoop
