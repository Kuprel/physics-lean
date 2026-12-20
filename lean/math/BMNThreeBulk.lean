import math.BMNThreeCross
import math.BMNFullBasis

/-!
# The reflected part of the four-site interaction on every cosine mode
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Real Matrix Comparison FullTrace
variable {J p d : ℕ}

theorem mirror_le (hJ : 2 ≤ J) (hp : p ≤ J) (hd : d ≤ 3) : mirror p d ≤ J := by
  unfold mirror
  split <;> omega

theorem cosine_at (n : ℕ) (hp : p ≤ J) :
    read (cosine J n) p = cos ((2*(p:ℝ)+1)*angle J n) := by
  rw [read_at _ hp]
  rfl

theorem reflected_cosine (hJ : 2 ≤ J) (n : ℕ) (hp : p ≤ J) (hd : d ≤ 3) :
    reflected d (cosine J n) p = cos ((2*(p:ℝ)+1)*angle J n) -
      cos ((2*(p:ℝ)+1)*angle J n-d*(2*angle J n)) := by
  rw [reflected,cosine_at n hp,cosine_at n (mirror_le hJ hp hd),mirror]
  split
  · rename_i h
    rw [Nat.cast_sub h]
    congr 2
    ring
  rename_i h
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,
    show (2*((d:ℝ)-p-1)+1)*angle J n = -((2*p+1)*angle J n-d*(2*angle J n)) by ring,cos_neg]

theorem reflected_pair (hJ : 2 ≤ J) (n : ℕ) (hp : p ≤ J) (hd : d ≤ 3) :
    reflected d (cosine J n) p + reflected d (cosine J n) (J-p) =
      2*(1-cos (d*(2*angle J n)))*cos ((2*(p:ℝ)+1)*angle J n) := by
  rw [reflected_cosine hJ n hp hd,reflected_cosine hJ n (Nat.sub_le J p) hd,Nat.cast_sub hp,
    show (2*((J:ℝ)-p)+1)*angle J n = n*(2*π)-(2*p+1)*angle J n by
      linear_combination 2*nodes J n,sub_sub,cos_nat_mul_two_pi_sub,cos_nat_mul_two_pi_sub,
    cos_sub,cos_add]
  ring

theorem cubic_symbol (a : ℝ) :
    120*(2*(1-cos (2*a))) - 48*(2*(1-cos (2*(2*a)))) +
      8*(2*(1-cos (3*(2*a)))) = eigen a^3/8 := by
  rw [cos_three_mul,cos_two_mul (2*a),cos_two_mul_eq_one_sub,eigen]
  ring

def bulkBoth (J p : ℕ) : Line J →ₗ[ℝ] ℝ where
  toFun u := bulk u p + bulk u (J-p)
  map_add' u v := by simp only [bulk,reflected,read_add]; ring
  map_smul' a u := by simp only [bulk,reflected,read_scale,RingHom.id_apply,smul_eq_mul]; ring

theorem bulk_cosine (hJ : 2 ≤ J) (n : ℕ) (hp : p ≤ J) :
    bulkBoth J p (cosine J n) = eigen (angle J n)^3/8 * read (cosine J n) p := by
  have u := reflected_pair hJ n hp (by decide : 1 ≤ 3)
  have v := reflected_pair hJ n hp (by decide : 2 ≤ 3)
  have w := reflected_pair hJ n hp (by decide : 3 ≤ 3)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at u v w
  rw [cosine_at n hp,← cubic_symbol]
  change bulk (cosine J n) p + bulk (cosine J n) (J-p) = _
  unfold bulk
  linear_combination 120*u - 48*v + 8*w

def cube (J : ℕ) := (1/8:ℝ) • (first J * (first J * first J))

theorem bulk_mode (hJ : 2 ≤ J) (n : ℕ) (hp : p ≤ J) :
    bulkBoth J p (mode J n) = read (cube J *ᵥ mode J n) p := by
  rw [cube,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,mode_eigen hJ,mulVec_smul,
    mode_eigen hJ,mulVec_smul,mulVec_smul,mode_eigen hJ,mode,map_smul,bulk_cosine hJ n hp]
  simp only [read_scale,smul_eq_mul]
  ring

theorem bulk_action (hJ : 2 ≤ J) {u : Line J} (hu : EvenLine u) (hp : p ≤ J) :
    bulk u p + bulk u (J-p) = read (cube J *ᵥ u) p := by
  change bulkBoth J p u = _
  rw [← complete hJ hu,assembled,map_sum,mulVec_sum,read_at _ hp,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,bulk_mode hJ _ hp,mulVec_smul,Pi.smul_apply,read_at _ hp]

end
end Theory.PlaneWave.ThreeLoop
