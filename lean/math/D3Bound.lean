import math.D3Hamiltonian

/-!
# Saturation and the angular momentum cutoff

A sum of three squares measures the energy above the oriented
charge, even for the maximal brane. At maximal size the cyclic circle
has collapsed and its angular velocity is immaterial. The pointlike
limit r = 0 is outside this positive-volume probe calculation.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Real Set

variable {N r v w : ℝ}

def defect (r v w : ℝ) :=
  v^2 + (1-r^2)*(w-1)^2 + (√(lapseSq r v w) - r)^2

theorem difference (N : ℝ) (h : 0 < lapseSq r v w) :
    2*(energy N r v w - momentum N r v w) = energy N r v w * defect r v w := by
  have a : energy N r v w * √(lapseSq r v w) = N*r^3 :=
    div_mul_cancel₀ _ (sqrt_pos.mpr h).ne'
  have b : √(lapseSq r v w) ^ 2 = 1-v^2-(1-r^2)*w^2 := sq_sqrt h.le
  unfold momentum defect
  linear_combination 2*r * a - energy N r v w * b

theorem circle {r : ℝ} (h : r ∈ Ioc (0:ℝ) 1) : 0 ≤ 1-r^2 := by
  nlinarith [h.1,h.2]

theorem signed_bound (hN : 0 < N) (hr : r ∈ Ioc (0:ℝ) 1) (h : 0 < lapseSq r v w) :
    momentum N r v w ≤ energy N r v w := by
  have h0 := hr.1
  have h1 := circle hr
  have h2 : 0 ≤ energy N r v w * defect r v w := by unfold energy defect; positivity
  linarith only [difference N h,h2]

theorem rotating (N : ℝ) (hr : 0 < r) :
    lapseSq r 0 1 = r^2 ∧ energy N r 0 1 = N*r^2 ∧ momentum N r 0 1 = N*r^2 := by
  have d : lapseSq r 0 1 = r^2 := by unfold lapseSq; ring
  have e : energy N r 0 1 = N*r^2 := by
    rw [energy,d,sqrt_sq hr.le]
    field_simp
  refine ⟨d,e,?_⟩
  rw [momentum,e]
  ring

theorem maximal (N w : ℝ) :
    lapseSq 1 0 w = 1 ∧ energy N 1 0 w = N ∧ momentum N 1 0 w = N := by
  simp [lapseSq,energy,momentum]

theorem saturates (hN : 0 < N) (hr : r ∈ Ioc (0:ℝ) 1) (h : 0 < lapseSq r v w) :
    energy N r v w = momentum N r v w ↔ v = 0 ∧ (r = 1 ∨ w = 1) := by
  constructor
  · intro e
    have h0 := hr.1
    have h1 := circle hr
    have hp : 0 < energy N r v w := by unfold energy; positivity
    have hd : defect r v w = 0 := by
      apply (mul_eq_zero.mp _).resolve_left hp.ne'
      rw [← difference N h,e,sub_self,mul_zero]
    rw [defect,add_eq_zero_iff_of_nonneg_left (by positivity) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (by positivity)] at hd
    refine ⟨sq_eq_zero_iff.mp hd.1.1,?_⟩
    rcases mul_eq_zero.mp hd.1.2 with a|a
    · left; nlinarith
    exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp a))
  · rintro ⟨rfl,rfl|rfl⟩
    · exact (maximal N w).2.1.trans (maximal N w).2.2.symm
    exact (rotating N hr.1).2.1.trans (rotating N hr.1).2.2.symm

theorem size (hN : 0 < N) (hr : r ∈ Ioc (0:ℝ) 1) (h : 0 < lapseSq r v w)
    (e : energy N r v w = momentum N r v w) : momentum N r v w = N*r^2 := by
  rcases (saturates hN hr h).mp e with ⟨rfl,rfl|rfl⟩
  · simpa using (maximal N w).2.2
  exact (rotating N hr.1).2.2

def Expanded (N J : ℝ) :=
  ∃ r ∈ Ioc (0:ℝ) 1, ∃ v w, 0 < lapseSq r v w ∧ energy N r v w = J ∧ momentum N r v w = J

theorem charge_range (hN : 0 < N) (J : ℝ) : Expanded N J ↔ 0 < J ∧ J ≤ N := by
  constructor
  · rintro ⟨r,hr,v,w,h,hE,hJ⟩
    have h0 := hr.1
    rw [← hJ,size hN hr h (hE.trans hJ.symm)]
    exact ⟨by positivity,mul_le_of_le_one_right hN.le (sub_nonneg.mp (circle hr))⟩
  rintro ⟨h,l⟩
  have a := div_pos h hN
  have b := sqrt_pos.mpr a
  have c := rotating N b
  have d : N * √(J/N)^2 = J := by rw [sq_sqrt a.le,mul_div_cancel₀ _ hN.ne']
  refine ⟨√(J/N),⟨b,sqrt_le_one.mpr ((div_le_one hN).mpr l)⟩,0,1,?_,
    c.2.1.trans d,c.2.2.trans d⟩
  rw [c.1,sq_sqrt a.le]
  exact a

end
end Theory.Giant
