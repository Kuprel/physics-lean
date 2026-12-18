import math.WilsonForms
import math.WilsonRadial

/-!
# Preserving positivity when one vector is integrated over an interval

Use the real mean value theorem once per sample. The cost of diagonal
terms grows linearly in the number of samples, while the quantity of
interest is quadratic. This avoids a completeness hypothesis on the
space carrying the positive kernel.
-/

set_option autoImplicit false

namespace Theory.WilsonRadial
noncomputable section
open Filter Topology Set WilsonForms WilsonForms.Combo

section Average
variable {X : Type*} {K : X → X → ℝ} {s D : ℝ}
    {f : ℝ → X} {G : X → ℝ → ℝ} {U : ℝ → ℝ}

def change (G : X → ℝ → ℝ) (s : ℝ) (x : X) := G x s - G x 0

theorem sample (q : 0 < s)
    (g : ∀ x, ∀ t ∈ Icc 0 s, HasDerivAt (G x) (K x (f t)) t)
    (h : ∀ t ∈ Icc 0 s, HasDerivAt U (change G s (f t)) t)
    (v : Combo X) (n : ℝ) :
    ∃ t ∈ Icc 0 s, s * (pair K v (atom (f t)) + n*change G s (f t)) =
      eval (change G s) v + n * (U s - U 0) := by
  let H (y : Combo X) (t : ℝ) := eval (fun x => G x t) y
  have dh (y : Combo X) (t : ℝ) (p : t ∈ Icc 0 s) :
      HasDerivAt (H y) (pair K y (atom (f t))) t := by
    induction y with
    | atom x => exact g x t p
    | sub x a w ih jh => exact ih.sub (jh.const_mul a)
  have e (y : Combo X) : H y s - H y 0 = eval (change G s) y := by
    induction y with
    | atom => rfl
    | sub x a w ih jh =>
      simp only [H,eval,smul_eq_mul] at *
      rw [← ih,← jh]
      ring
  let A (t : ℝ) := H v t + n*U t
  let B (t : ℝ) := pair K v (atom (f t)) + n*change G s (f t)
  have j (t : ℝ) (p : t ∈ Icc 0 s) : HasDerivAt A (B t) t :=
    (dh v t p).add ((h t p).const_mul n)
  obtain ⟨x,p,a⟩ := exists_hasDerivAt_eq_slope A B q
    (fun t b => (j t b).continuousAt.continuousWithinAt)
    (fun t b => j t (Ioo_subset_Icc_self b))
  refine ⟨x,Ioo_subset_Icc_self p,?_⟩
  rw [sub_zero,eq_div_iff q.ne'] at a
  unfold A B at a
  linarith only [a,e v]

theorem net (q : 0 < s) (sym : ∀ x y, K x y = K y x)
    (pos : ∀ v, 0 ≤ pair K v v) (diag : ∀ t ∈ Icc 0 s, K (f t) (f t) ≤ D)
    (g : ∀ x, ∀ t ∈ Icc 0 s, HasDerivAt (G x) (K x (f t)) t)
    (h : ∀ t ∈ Icc 0 s, HasDerivAt U (change G s (f t)) t)
    (n : ℕ) (v : Combo X) :
    0 ≤ pair K v v + 2*n*eval (change G s) v +
      n * (n-1:ℝ) * (U s - U 0) + n*s^2*D := by
  induction n generalizing v with
  | zero => simpa using pos v
  | succ n ih =>
    obtain ⟨t,p,e⟩ := sample q g h v n
    have a := ih (sub v (-s) (atom (f t)))
    rw [left,right,right,pair_symm _ sym (atom (f t)) v,atom_pair] at a
    simp only [eval,smul_eq_mul] at a
    push_cast
    linarith only [a,mul_le_mul_of_nonneg_left (diag t p) (sq_nonneg s),e]


theorem mean_square (q : 0 < s) (sym : ∀ x y, K x y = K y x)
    (pos : ∀ v, 0 ≤ pair K v v) (diag : ∀ t ∈ Icc 0 s, K (f t) (f t) ≤ D)
    (g : ∀ x, ∀ t ∈ Icc 0 s, HasDerivAt (G x) (K x (f t)) t)
    (h : ∀ t ∈ Icc 0 s, HasDerivAt U (change G s (f t)) t)
    (x : X) : change G s x ^ 2 ≤ K x x * (U s - U 0) := by
  have e (z : ℝ) : 0 ≤ K x x * (z*z) + (2*change G s x)*z + (U s - U 0) := by
    let A := K x x * (z*z) + (2*change G s x)*z + (U s - U 0)
    by_contra! ha
    have l : 0 < -A := neg_pos.mpr ha
    obtain ⟨n,b⟩ := exists_nat_gt (max 0 ((s^2*D-(U s-U 0)) / (-A)))
    obtain ⟨a,c⟩ := max_lt_iff.mp b
    rw [div_lt_iff₀ l] at c
    have u := net q sym pos diag g h n (sub (atom x) (1-n*z) (atom x))
    simp only [left,right,atom_pair,eval,smul_eq_mul] at u
    unfold A at c
    linarith only [u,mul_lt_mul_of_pos_left c a]
  have a := discrim_le_zero e
  unfold discrim at a
  linarith only [a]


end Average


namespace Profile
variable (P : Profile) {s t : ℝ}

/-- The first slot is a time derivative. The other slots are spatial
second derivatives summed at nonnegative later shifts. -/
def block (t : ℝ) : Option ℝ → Option ℝ → ℝ
  | none, none => P.W t
  | none, some y => -((t + max 0 y) * P.J (t + max 0 y)) / 9
  | some x, none => -((t + max 0 x) * P.J (t + max 0 x)) / 9
  | some x, some y => P.J (t + max 0 x + max 0 y)

theorem block_symm (t : ℝ) (x y : Option ℝ) : P.block t x y = P.block t y x := by
  cases x <;> cases y <;> try rfl
  simp only [block,add_right_comm]

def integrand (t s : ℝ) : Option ℝ → ℝ → ℝ
  | none => fun y => P.K (t+y)
  | some x => fun y => P.slope (t+2*s) (t + max 0 x + y)

def area (t s x : ℝ) :=
  P.primitive (t+2*s) (t+s+x) - P.primitive (t+2*s) (t+x)

theorem integrand_diff (p : 0 < t) (q : 0 < s) (x : Option ℝ) (y : ℝ) (b : y ∈ Icc 0 s) :
    HasDerivAt (P.integrand t s x) (P.block t x (some y)) y := by
  have h := b.1
  cases x with
  | none =>
    rw [block,integrand,max_eq_right h]
    exact (P.k_deriv _ (by linarith : 0 < t+y)).comp_const_add t y
  | some x =>
    rw [block,integrand,max_eq_right h]
    exact (P.slope_deriv (by positivity) (by positivity)).comp_const_add _ _

theorem area_diff (p : 0 < t) (q : 0 < s) (x : ℝ) (b : x ∈ Icc 0 s) :
    HasDerivAt (P.area t s) (change (P.integrand t s) s (some x)) x := by
  have h := b.1
  simp only [change,integrand,max_eq_right h,add_zero,add_right_comm t x s]
  exact ((P.primitive_deriv (by positivity) (by positivity)).comp_const_add _ _).sub
    ((P.primitive_deriv (by positivity) (by positivity)).comp_const_add _ _)

theorem gram_of_block (c : ContinuousOn P.J (Ioi 0))
    (h : ∀ t, 0 < t → ∀ v, 0 ≤ pair (P.block t) v v) : P.Gram := by
  intro t s p q
  have r : ContinuousOn (fun y => P.J (t+y+y)) (Icc 0 s) :=
    c.comp (by fun_prop : ContinuousOn (fun y => t + y + y) (Icc 0 s))
      (fun y hy => by change 0 < t+y+y; linarith [hy.1])
  obtain ⟨d,_,b⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr q.le) r
  have j (y : ℝ) (hy : y ∈ Icc 0 s) :
      P.block t (some y) (some y) ≤ P.J (t+d+d) := by
    rw [block,max_eq_right hy.1]
    exact b hy
  have a := mean_square q (P.block_symm t) (h t p) j (P.integrand_diff p q)
    (P.area_diff p q) none
  simp only [change,integrand,block,area,add_zero,
    show t+s+s = t+2*s by ring,primitive_self] at a
  linarith only [a]



end Profile


end
end Theory.WilsonRadial
