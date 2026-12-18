import math.WilsonHankel

/-!
# Recovering the rate of a correlation from adjacent differences

The second difference cancels the stationary part. For a reflected
correlation, geometric decay of these differences at arbitrarily
late even indices gives a contraction of the entire centered sequence
at the same rate.
-/

set_option autoImplicit false

namespace Theory.WilsonHankel
noncomputable section
open Set Filter Topology

/-- Every two consecutive translates have a positive semidefinite
two-by-two Hankel matrix. -/
def HankelSteps (f : ℕ → ℝ) : Prop :=
  ∀ i, ∀ a : ℝ, 2*a*f (i+1) ≤ a^2*f i + f (i+2)

variable {s f : ℕ → ℝ} {r : ℝ}

theorem scaled_bound (h : ∀ i, f (i+1) ≤ r * f i) (p : 0 ≤ r) (n : ℕ) :
    f n ≤ f 0 * r^n := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',← mul_assoc,mul_comm (f 0),mul_assoc]
    exact (h i).trans (mul_le_mul_of_nonneg_left ih p)

/-- A cofinal geometric estimate on even sites controls all
successive quotients, without assuming nonvanishing. -/
theorem HankelSteps.ratio_iff (h : HankelSteps f) (p : 0 < r) :
    (∀ i, f (i+1) ≤ r*f i) ↔
      ∃ A : ℝ, ∃ᶠ i in atTop, f (2*i) ≤ A * (r^2)^i := by
  constructor
  · intro u
    refine ⟨f 0, Eventually.frequently (Eventually.of_forall fun i => ?_)⟩
    rw [← pow_mul]
    exact scaled_bound u p.le _
  rintro ⟨A,u⟩
  let g (i : ℕ) := f i / r^i
  have e : Antitone g := by
    apply convex_sparse (A := A)
    · intro n
      simp only [g,pow_succ]
      field_simp
      linarith only [h n r]
    · refine u.mono fun i b => ?_
      exact (div_le_iff₀ (by positivity : 0 < r^(2*i))).mpr (by rwa [pow_mul])
  intro i
  have b := e (Nat.le_succ i)
  simp only [g,pow_succ] at b
  field_simp at b
  exact b

theorem antitone_of_convex_limit {b : ℝ}
    (h : ∀ i, 0 ≤ secondDiff s i) (l : Tendsto s atTop (𝓝 b)) :
    Antitone s := by
  obtain ⟨C,c⟩ := l.bddAbove_range
  refine convex_sparse (A := C) (fun i => ?_)
    (Eventually.frequently (Eventually.of_forall fun _ => c (mem_range_self _)))
  have a := h i
  unfold secondDiff at a
  linarith only [a]

theorem second_limit {b : ℝ} (l : Tendsto s atTop (𝓝 b)) :
    Tendsto (secondDiff s) atTop (𝓝 0) := by
  unfold secondDiff
  simpa only [Function.comp_def,show b - 2*b + b = 0 by ring] using
    (l.sub ((l.comp (tendsto_add_atTop_nat 1)).const_mul 2)).add
      (l.comp (tendsto_add_atTop_nat 2))

theorem HankelSteps.anti {b : ℝ} (h : HankelSteps f) (l : Tendsto f atTop (𝓝 b)) :
    Antitone f := by
  refine antitone_of_convex_limit (fun i => ?_) l
  unfold secondDiff
  linarith only [h i 1]

theorem HankelSteps.positive {b : ℝ} (h : HankelSteps (secondDiff s))
    (l : Tendsto s atTop (𝓝 b)) (d : StrictAnti s) (i : ℕ) : 0 < secondDiff s i := by
  by_contra! e
  have a := h.anti (second_limit l)
  have z : Antitone (fun j => -s (j+i)) := by
    apply antitone_of_convex_limit _ (l.comp (tendsto_add_atTop_nat i)).neg
    intro j
    have u := (a (Nat.le_add_left i j)).trans e
    simp only [secondDiff,Function.comp_def] at u ⊢
    rw [show j+1+i = j+i+1 by omega,show j+2+i = j+i+2 by omega]
    linarith
  exact (d (Nat.add_lt_add_right Nat.zero_lt_one i)).not_ge (neg_le_neg_iff.mp (z (Nat.zero_le 1)))

/-- A quotient bound survives summing twice from infinity.
The zero boundary value eliminates both affine integration constants. -/
theorem recover_ratio (l : Tendsto s atTop (𝓝 0))
    (h : ∀ i, secondDiff s (i+1) ≤ r*secondDiff s i) (i : ℕ) :
    s (i+1) ≤ r*s i := by
  let g (n : ℕ) := r*s n - s (n+1)
  have a : Tendsto g atTop (𝓝 0) := by
    simpa only [Function.comp_def,g,mul_zero,sub_zero] using
      (l.const_mul r).sub (l.comp (tendsto_add_atTop_nat 1))
  have b : Antitone g := by
    apply antitone_of_convex_limit _ a
    intro n
    have t := h n
    simp only [secondDiff,g] at t ⊢
    linarith only [t]
  exact sub_nonneg.mp (b.le_of_tendsto a i)

theorem HankelSteps.recover_iff (h : HankelSteps (secondDiff s))
    (l : Tendsto s atTop (𝓝 0)) (p : 0 < r) :
    (∀ i, s (i+1) ≤ r*s i) ↔ ∀ i, secondDiff s (i+1) ≤ r*secondDiff s i := by
  refine ⟨fun b => ?_,recover_ratio l⟩
  have a := h.anti (second_limit l)
  have q := antitone_of_convex_limit (a.le_of_tendsto (second_limit l)) l
  apply (h.ratio_iff p).mpr
  refine ⟨s 0,Eventually.frequently (Eventually.of_forall fun i => ?_)⟩
  rw [← pow_mul]
  apply le_trans _ (scaled_bound b p.le (2*i))
  unfold secondDiff
  linarith only [q (Nat.le_succ (2*i+1)),q.le_of_tendsto l (2*i+1)]


/-- Reflection positivity for a difference of two translates.
Subtracting any constant from the diagonal gives the same test. -/
theorem Path.second_hankel {Y : Type*} {K : Y → Y → ℝ} {D : Set Y}
    {Q : ℝ → ℝ} {w : ℝ → Y} (b : Path K D Q w) (p : PositiveOn K D)
    {v : ℝ} (pv : 0 ≤ v) (c : ℝ) :
    HankelSteps (secondDiff (fun n : ℕ => Q (v*n) - c)) := by
  intro n a
  have h : 0 ≤ v*n/2 := by positivity
  have j : 0 ≤ v*n/2+v := by positivity
  have k : 0 ≤ v*n/2+2*v := by positivity
  have e := p.combinations _ (b.inside _ k) _ (b.inside _ j)
    _ (b.inside _ j) _ (b.inside _ h) a
  simp only [test,cross,quadratic,b.pair _ _ h h,b.pair _ _ h j,b.pair _ _ h k,
    b.pair _ _ j h,b.pair _ _ j j,b.pair _ _ j k,b.pair _ _ k h,b.pair _ _ k j,
    b.pair _ _ k k] at e
  simp only [secondDiff,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring_nf at e ⊢
  linarith only [e]


/-- Strict contraction of the correlation forces strict contraction
of the second differences, including at the optimal rate. -/
theorem HankelSteps.strict (h : HankelSteps (secondDiff s))
    (l : Tendsto s atTop (𝓝 0)) (p : 0 < r)
    (u : ∀ i, s (i+1) < r*s i) (i : ℕ) :
    secondDiff s (i+1) < r*secondDiff s i := by
  by_contra! z
  have g (n : ℕ) (b : i ≤ n) : r*secondDiff s n ≤ secondDiff s (n+1) := by
    induction n,b using Nat.le_induction with
    | base => exact z
    | succ n _ ih =>
      linarith only [h n r,mul_le_mul_of_nonneg_left ih p.le]
  let a (n : ℕ) := s (n+i+1) - r*s (n+i)
  have e : Tendsto a atTop (𝓝 0) := by
    have t := l.comp (tendsto_add_atTop_nat i)
    simpa only [a,Function.comp_def,mul_zero,sub_zero] using
      (l.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat i))).sub (t.const_mul r)
  have b : Antitone a := by
    apply antitone_of_convex_limit _ e
    intro n
    have j := g (n+i) (Nat.le_add_left ..)
    simp only [secondDiff,a] at j ⊢
    rw [show n+1+i = n+i+1 by omega,show n+2+i = n+i+2 by omega]
    linarith only [j]
  exact (u (0+i)).not_ge (sub_nonneg.mp (b.le_of_tendsto e 0))



section
variable {ι : Type*} {l : Filter ι} [l.NeBot] {M : ι → ℕ} {F : ι → ℕ → ℝ}

/-- A single successful comparison arbitrarily far out in arbitrarily
large boxes. The comparison site can depend on the box. -/
def LateRatio (l : Filter ι) (M : ι → ℕ) (F : ι → ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ n, ∃ᶠ x in l, ∃ i, n ≤ i ∧ i+1 ≤ M x ∧ F x (i+1) ≤ u*F x i

theorem LateRatio.contract (h : LateRatio l M F (r^2)) (p : 0 < r)
    (b : ∀ᶠ x in l, Segment (F x) (M x))
    (v : ∀ i, Tendsto (fun x => F x i) l (𝓝 (secondDiff s (2*i))))
    (q : HankelSteps (secondDiff s)) (t : Tendsto s atTop (𝓝 0)) :
    ∀ i, s (i+1) ≤ r*s i := by
  apply (q.recover_iff t p).mpr
  apply (q.ratio_iff p).mpr
  exact ⟨_, (Eventually.of_forall (moving_ratio (pow_pos p 2) v b h)).frequently⟩

theorem lateRatio_of_strict (p : 0 < r) (m : Tendsto M l atTop)
    (v : ∀ i, Tendsto (fun x => F x i) l (𝓝 (secondDiff s (2*i))))
    (q : HankelSteps (secondDiff s)) (t : Tendsto s atTop (𝓝 0))
    (c : ∀ i, s (i+1) < r*s i) : LateRatio l M F (r^2) := by
  intro i
  have a : secondDiff s (2*(i+1)) < r^2 * secondDiff s (2*i) := by
    rw [Nat.mul_succ,sq,mul_assoc]
    exact (q.strict t p c _).trans (mul_lt_mul_of_pos_left (q.strict t p c _) p)
  have u := (v (i+1)).eventually_lt ((v i).const_mul (r^2)) a
  apply Eventually.frequently
  filter_upwards [m.eventually (eventually_ge_atTop (i+1)),u] with x e f
  exact ⟨i,le_rfl,e,f.le⟩

end


end
end Theory.WilsonHankel
