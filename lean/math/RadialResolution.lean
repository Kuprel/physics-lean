import math.RadialProducts

/-!
# Finite-height resolution with an explicit remainder

In the stated budget convention the squared ratio has error at most
2 M²/h⁴ once h² ≥ M. The separation criterion includes equality of
the two closed error intervals at their first point of contact.
-/
namespace Theory.RadialEnvelope
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.HeightProbe Set

variable {t x y a b c d M ε : ℝ}

theorem Budget.lower (u : Budget t 1 x a b) (h : b*t ≤ 1) :
    3/4 ≤ x := by linarith [(abs_le.mp u.drift).1]

theorem ratio_aux {z r : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ M)
    (hy : 3/4 ≤ y) (dy : |y-1| ≤ M/4*t) (hz : |z| ≤ M/4*t) (hr : |r| ≤ M/4*t)
    (e : |z-r| ≤ 2*(M-1)*t^2) :
    |z/y| ≤ M*t/3 ∧ |z/y-r| ≤ 3/4*M^2*t^2 := by
  have p : 0 < y := by linarith
  constructor
  · rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [mul_le_mul_of_nonneg_right hy (mul_nonneg hm ht)]
  have z' : z/y-r = ((z-r) - r*(y-1))/y := by field_simp; ring
  rw [z',abs_div,abs_of_pos p,div_le_iff₀ p]
  have er := (abs_sub _ _).trans (add_le_add e (show |r*(y-1)| ≤ (M/4*t)*(M/4*t) by
    rw [abs_mul]
    exact mul_le_mul hr dy (abs_nonneg _) (by positivity)))
  refine er.trans ?_
  have q := mul_nonneg (sq_nonneg (M-2)) (sq_nonneg t)
  have k := mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg M) (sq_nonneg t))
  linarith

theorem ratio (u : Budget t 1 x a b) (v : Budget t 1 y c d)
    (ht : 0 ≤ t) (defM : M = 1+b+d) (h : M*t ≤ 1) :
    3/4 ≤ x ∧ 3/4 ≤ y ∧ |(x/y)^2-1-2*(a-c)*t| ≤ 2*M^2*t^2 := by
  have b₀ := u.nonneg
  have d₀ := v.nonneg
  have m₀ : 0 ≤ M := by linarith
  have T := mul_le_mul_of_nonneg_right (show b+d ≤ M by linarith) ht
  have D := mul_le_mul_of_nonneg_right (show d ≤ M by linarith) ht
  have l := v.lower (D.trans h)
  refine ⟨u.lower ((mul_le_mul_of_nonneg_right (by linarith : b ≤ M) ht).trans h),l,?_⟩
  have hy : 0 < y := by linarith
  have p : |x-y| ≤ M/4*t := (abs_sub_le x 1 y).trans (by
    rw [abs_sub_comm 1 y]
    linarith [u.drift,v.drift])
  have r : |(a-c)*t| ≤ M/4*t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [u.slope,v.slope])) ht
  have w : |x-y-(a-c)*t| ≤ 2*(M-1)*t^2 := by
    rw [show x-y-(a-c)*t = x-1-a*t-(y-1-c*t) by ring,defM]
    exact (abs_sub _ _).trans (by linarith [u.error,v.error])
  obtain ⟨z,k⟩ := ratio_aux ht m₀ l (by linarith [v.drift]) p r w
  have j : (x/y)^2-1-2*(a-c)*t = ((x-y)/y)^2 + 2*((x-y)/y-(a-c)*t) := by
    field_simp
    ring
  rw [j]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have s := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at s
  linarith [mul_nonneg (sq_nonneg M) (sq_nonneg t)]

theorem effective (X Y : Product) {h : ℝ} (hh : 0 < h)
    (m : M = 1 + X.budget + Y.budget) (hm : M ≤ h^2) :
    3/4 ≤ X.value h ∧ 3/4 ≤ Y.value h ∧
    |(X.value h/Y.value h)^2 - 1 - 2*(X.slope-Y.slope)/h^2| ≤ 2*M^2/h^4 := by
  have z : M*(1/h^2) ≤ 1 := by rw [← div_eq_mul_one_div]; exact (div_le_one (by positivity)).mpr hm
  have r := ratio (product X h) (product Y h) (by positivity) m z
  rw [show (1/h^2)^2 = 1/h^4 by ring, ← div_eq_mul_one_div,← div_eq_mul_one_div] at r
  exact r

theorem distinguish_iff (P ε : ℝ) : distinguish P ε ↔ 2*ε < |P-1| := by
  rw [distinguish,Set.disjoint_left]
  constructor
  · intro h
    by_contra! k
    obtain ⟨l,r⟩ := abs_le.mp k
    exact h (a := (P+1)/2) (by constructor <;> linarith) (by constructor <;> linarith)
  intro h x a b
  obtain ⟨l,r⟩ := a
  obtain ⟨u,v⟩ := b
  exact h.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem decision {P A E : ℝ} (ha : 0 ≤ A) (h : |P-1-A| ≤ E) (ε : ℝ) :
    (2*ε < A-E → distinguish P ε) ∧ (A+E ≤ 2*ε → ¬distinguish P ε) := by
  rw [distinguish_iff]
  obtain ⟨lo,hi⟩ := abs_le.mp h
  constructor
  · intro i
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  intro i j
  exact j.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem solution : UnsolvedTargets.finiteHeightResolution := by
  intro X Y p c M h hh hl P E
  have mx := (product X h).nonneg
  have my := (product Y h).nonneg
  have hm : 0 ≤ M := by unfold M; linarith
  obtain ⟨u,v,w⟩ := effective X Y hh (M := M) rfl (by linarith)
  have t : |P-1-2*c/h^2| ≤ E :=
    w.trans (div_le_div_of_nonneg_right (by linarith [sq_nonneg M]) (by positivity))
  exact ⟨(by linarith : 0 < X.value h).ne',(by linarith : 0 < Y.value h).ne',
    t,fun ε _ => decision (by unfold c; positivity) t ε⟩

end
end Theory.RadialEnvelope
