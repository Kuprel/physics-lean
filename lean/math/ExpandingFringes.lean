import math.ExpandingHistory

/-!
# Uniform conditioning of the two clock readings

Both phases stay inside [1/64,1/2]. The derivative of either fringe
is bounded away from zero there. This aligns the two fits at the first
history's event times and bounds the remaining proper time discrepancy.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Real

abbrev phaseWindow := Icc (1/64:ℝ) (1/2)

def rate (p : ℝ) := 2*p*(1-p)*sin (1/64)

theorem rate_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < rate p :=
  mul_pos (mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2))
    (sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three]))

theorem dfringe (p t : ℝ) : HasDerivAt (fringe p) (-(2*p*(1-p))*sin t) t := by
  apply ((((Real.hasDerivAt_cos t).const_sub 1).const_mul (2*p*(1-p))).const_sub 1).congr_deriv
  ring

theorem one_sided {p x y : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ phaseWindow)
    (hy : y ∈ phaseWindow) (h : x ≤ y) :
    (y-x)*rate p ≤ fringe p x-fringe p y := by
  obtain ⟨z,hz,e⟩ := difference h (fun t _ => dfringe p t)
  have k := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ (1:ℝ)/64 by linarith [pi_gt_three])
    (show z ≤ π/2 by linarith [pi_gt_three,hz.2,hy.2]) (hx.1.trans hz.1)
  have r := mul_le_mul_of_nonneg_left k
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.1.le)
      (sub_nonneg.mpr hp.2.le)) (sub_nonneg.mpr h))
  unfold rate
  linarith

theorem align {p x y ε : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ phaseWindow)
    (hy : y ∈ phaseWindow) (h : |fringe p x-fringe p y| ≤ ε) :
    |x-y| ≤ ε/rate p := by
  rw [le_div_iff₀ (rate_pos hp)]
  rcases le_total x y with l|l
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    exact (one_sided hp hx hy l).trans ((le_abs_self _).trans h)
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact (one_sided hp hy hx l).trans ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans h))

variable {P Q : Parameters} (A : History P) {s t : ℝ}

theorem proper (h : t ∈ Icc (0:ℝ) (1/4)) : A.τ t ∈ Icc t (2*t) := by
  have r (s : ℝ) (hs : s ∈ Icc 0 t) := A.evolves s ⟨hs.1,hs.2.trans h.2⟩
  obtain ⟨x,hx,e⟩ := difference h.1 (fun s hs => (r s hs).2.2)
  obtain ⟨l,u⟩ := (r x hx).1
  rw [A.start.2,sub_zero,sub_zero] at e
  constructor <;> nlinarith [h.1]

theorem proper_lip (a : s ∈ Icc (0:ℝ) (1/4)) (b : t ∈ Icc (0:ℝ) (1/4)) :
    |A.τ s-A.τ t| ≤ 2*|s-t| := by
  have k {x y : ℝ} (u : x ∈ Icc (0:ℝ) (1/4)) (v : y ∈ Icc (0:ℝ) (1/4)) (l : x ≤ y) :
      |A.τ y-A.τ x| ≤ 2*|y-x| := by
    have r (w : ℝ) (hw : w ∈ Icc x y) := A.evolves w ⟨u.1.trans hw.1,hw.2.trans v.2⟩
    obtain ⟨z,hz,e⟩ := difference l (fun w hw => (r w hw).2.2)
    obtain ⟨i,j⟩ := (r z hz).1
    rw [e,abs_mul,abs_of_pos (show 0 < A.a z by linarith)]
    exact mul_le_mul_of_nonneg_right j (abs_nonneg _)
  rcases le_total t s with l|l
  · exact k b a l
  rw [abs_sub_comm,abs_sub_comm s t]
  exact k a b l

theorem limits {x : Fin 3 → ℝ} (hx : times x) (i : Fin 3) :
    x i ∈ Icc (1/32:ℝ) (6/32) := by
  have l : (0:ℝ) ≤ i.val := by positivity
  have r : (i.val:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  constructor <;> linarith [(hx i).1,(hx i).2]

theorem phase_limits (h : t ∈ Icc (1/32:ℝ) (6/32)) :
    t ∈ Icc (0:ℝ) (1/4) ∧ t ∈ phaseWindow ∧ 3/4*A.τ t ∈ phaseWindow := by
  obtain ⟨u,v⟩ := h
  have z : t ∈ Icc (0:ℝ) (1/4) := ⟨by linarith,by linarith⟩
  have k := proper A z
  exact ⟨z,⟨by linarith,by linarith⟩,⟨by linarith [k.1],by linarith [k.2]⟩⟩

def alignment : ℝ := 2/rate (7/25) + (4/3)/rate (24/25)

theorem alignment_pos : 0 < alignment := by
  have a := rate_pos (show (7/25:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  have b := rate_pos (show (24/25:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  unfold alignment
  positivity

theorem proper_error (B : History Q) {x y : Fin 3 → ℝ} {ε : ℝ}
    (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y ε) (i : Fin 3) :
    |A.τ (x i)-B.τ (x i)| ≤ alignment*ε := by
  obtain ⟨a,b,c⟩ := phase_limits A (limits hx i)
  obtain ⟨d,e,f⟩ := phase_limits B (limits hy i)
  have j := align (p := 7/25) (by constructor <;> norm_num) b e (h i).1
  have k := align (p := 24/25) (by constructor <;> norm_num) c f (h i).2
  rw [← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 3/4 by norm_num)] at k
  have u := proper_lip B d a
  rw [abs_sub_comm (y i)] at u
  refine (abs_sub_le _ (B.τ (y i)) _).trans ?_
  unfold alignment
  simp only [div_eq_mul_inv] at j k ⊢
  linarith

end
end Theory.ExpandingHistory
