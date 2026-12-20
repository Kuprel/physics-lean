import math.ShellRigidity

/-!
# Three returns of one rotating clock

With step in (0, π) and no collision at lag three, the first three
returns determine the exponent, radius parameter and step. The proof
allows different steps in the two fits. At two lags an exact collision
already occurs between exponents two and four.
-/
namespace Theory.ThreeReturns
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set
open scoped InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def axis (a : Clock) (i : Fin 4) : Plane :=
  WithLp.toLp 2 ![cos ((i.val:ℝ)*a.step),sin ((i.val:ℝ)*a.step)]

theorem axis_dot (a : Clock) (i j : Fin 4) :
    ⟪axis a i,axis a j⟫_ℝ = cos ((j.val:ℝ)*a.step - (i.val:ℝ)*a.step) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [axis,dotProduct,Fin.sum_univ_two,cos_sub]

theorem axis_unit (a : Clock) (i : Fin 4) : ‖axis a i‖ = 1 := by
  have h := axis_dot a i i
  rw [sub_self,cos_zero,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (axis a i)]

theorem inside (a : Clock) : cos a.step ∈ Ioo (-1:ℝ) 1 := by
  have m := Ioo_subset_Icc_self a.branch
  have l := strictAntiOn_cos m (right_mem_Icc.mpr pi_pos.le) a.branch.2
  have r := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) m a.branch.1
  rw [cos_pi] at l
  rw [cos_zero] at r
  exact ⟨l,r⟩

theorem lag (a : Clock) (i j : Fin 4) (h : i ≤ j) :
    ⟪axis a i,axis a j⟫_ℝ = cos (((j.val-i.val : ℕ):ℝ)*a.step) := by
  rw [axis_dot,Nat.cast_sub (show i.val ≤ j.val from h),sub_mul]

theorem different (a : Clock) (i j : Fin 4) (h : i < j) : axis a i ≠ axis a j := by
  intro eq
  have k := lag a i j h.le
  rw [eq,real_inner_self_eq_norm_sq,axis_unit,one_pow] at k
  have h₁ := (inside a).1
  have h₂ := (inside a).2
  rcases show j.val-i.val = 1 ∨ j.val-i.val = 2 ∨ j.val-i.val = 3 by omega with l|l|l
  · rw [l,Nat.cast_one,one_mul] at k
    exact h₂.ne k.symm
  · rw [l,Nat.cast_ofNat,cos_two_mul] at k
    nlinarith
  rw [l,Nat.cast_ofNat] at k
  exact a.distinct k.symm

theorem axis_injective (a : Clock) : Function.Injective (axis a) := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (different a i j h eq).elim
  · exact h
  exact (different a j i h eq.symm).elim

variable {a b : Clock}

theorem table (h₁ : a.read 1 = b.read 1) (h₂ : a.read 2 = b.read 2)
    (h₃ : a.read 3 = b.read 3) (i j : Fin 4) :
    signal a.d a.u ((1-⟪axis a i,axis a j⟫_ℝ)/2) =
      signal b.d b.u ((1-⟪axis b i,axis b j⟫_ℝ)/2) := by
  have k (n : ℕ) (l : n < 4) : a.read n = b.read n := by
    interval_cases n
    · simp [Clock.read,signal]
    · exact h₁
    · exact h₂
    · exact h₃
  rcases le_total i j with h|h
  · rw [lag a i j h,lag b i j h]
    exact k (j.val-i.val) (by omega)
  rw [real_inner_comm,real_inner_comm (axis b j),lag a j i h,lag b j i h]
  exact k (i.val-j.val) (by omega)

theorem rigidity (h₁ : a.read 1 = b.read 1) (h₂ : a.read 2 = b.read 2)
    (h₃ : a.read 3 = b.read 3) : a = b := by
  have n : 1 + Module.finrank ℝ Plane < Fintype.card (Fin 4) := by simp [Plane]
  obtain ⟨d,fit⟩ := ShellRigidity.identify (axis_unit a) (axis_injective a)
    (axis_unit b) (axis_injective b) n n a.positive b.positive
    (by have := a.valid; omega) (by have := b.valid; omega) (table h₁ h₂ h₃)
  have one := fit 0 1
  have two := fit 0 2
  norm_num [axis_dot,cos_two_mul] at one two
  have p := mul_pos a.positive (sub_pos.mpr (inside a).2)
  have z : a.u*(1-cos a.step)*(cos a.step-cos b.step) = 0 := by
    linear_combination two/2 - (1+cos b.step)*one
  have c := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left p.ne')
  have s := strictAntiOn_cos.injOn (Ioo_subset_Icc_self a.branch) (Ioo_subset_Icc_self b.branch) c
  rw [c] at one
  have u := mul_right_cancel₀ (sub_pos.mpr (inside b).2).ne' one
  cases a
  cases b
  simp_all only

def first : Clock :=
  ⟨2,le_rfl,9,by norm_num, arccos (1/3),
    ⟨arccos_pos.mpr (by norm_num),arccos_lt_pi.mpr (by norm_num)⟩,
    by rw [cos_three_mul,cos_arccos (by norm_num) (by norm_num)]; norm_num⟩

def second : Clock :=
  ⟨4,by norm_num,2,by norm_num, π/2,
    ⟨by positivity,by linarith [pi_pos]⟩, by rw [cos_three_mul,cos_pi_div_two]; norm_num⟩

theorem collision :
    first.read 1 = 1/256 ∧ second.read 1 = 1/256 ∧
    first.read 2 = 1/6561 ∧ second.read 2 = 1/6561 ∧
    first.read 3 = (3/28)^4 ∧ second.read 3 = 1/256 := by
  norm_num [first,second,Clock.read,signal,cos_two_mul,cos_three_mul,cos_pi_div_two,
    cos_arccos (show (-1:ℝ) ≤ 1/3 by norm_num) (by norm_num)]

theorem solution : UnsolvedTargets.threeReturnClock := by
  constructor
  · intro a b i j k
    rw [rigidity i j k]
    exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  obtain ⟨a,b,c,d,e,f⟩ := collision
  exact ⟨first,second,by decide,a.trans b.symm,c.trans d.symm,by rw [e,f]; norm_num⟩

end
end Theory.ThreeReturns
