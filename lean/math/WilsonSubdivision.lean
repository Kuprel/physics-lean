import math.WilsonHankel

/-!
# Testing rational rates with integral translations

Rescale the finite Hankel segments an arbitrary number of times.
A bounded subsequence of rescaled endpoints forces a geometric
bound on the limiting increments. Positivity on the full path
then yields a finer grid test without resampling any finite segment.
-/

set_option autoImplicit false

namespace Theory.WilsonHankel
noncomputable section
open Set Filter Topology

theorem Segment.amplify {s : ℕ → ℝ} {m : ℕ} (h : Segment s m) (t : ℕ) :
    Segment (fun i => (16:ℝ)^(t*i) * s i) m := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    simp only [Nat.succ_mul,pow_add]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using ih.scale

/-- A uniform fourth-power bound is needed only at the moving endpoint
and only on a cofinal set. The fixed-index limits use the whole filter. -/
theorem endpoint_antitone {ι : Type*} {l : Filter ι} {s : ℕ → ℝ}
    {M : ι → ℕ} {f : ι → ℕ → ℝ} {t : ℕ}
    (p : ∀ i, 0 ≤ s i) (v : ∀ i, Tendsto (fun x => f x i) l (𝓝 (s i)))
    (b : ∀ᶠ x in l, Segment (f x) (M x)) (g : Tendsto M l atTop)
    {A : ℝ} (e : ∃ᶠ x in l, ((16:ℝ)^(t*M x) * f x (M x))^4 ≤ A) :
    Antitone (fun i => (16:ℝ)^(t*i) * s i) := by
  let F (x : ι) (i : ℕ) := (16:ℝ)^(t*i) * f x i
  have z (i : ℕ) : Tendsto (fun x => F x i) l (𝓝 ((16:ℝ)^(t*i) * s i)) :=
    tendsto_const_nhds.mul (v i)
  apply (matrix_dichotomy (fun i => mul_nonneg (by positivity) (p i)) z
    (b.mono (fun _ a => a.amplify t))).resolve_right
  rintro ⟨q,B,n,hq,hB,y⟩
  have u := Tendsto.comp (tendsto_pow_atTop_atTop_of_one_lt hq) g
  have d : Tendsto (fun x : ℝ => x ^ 4) atTop atTop := tendsto_pow_atTop (by decide)
  have a := Tendsto.comp d (Tendsto.const_mul_atTop hB u)
  obtain ⟨x,r,h,t₁,t₂⟩ := (e.and_eventually
    (y.and ((g.eventually (eventually_ge_atTop n)).and
      (a.eventually (eventually_gt_atTop A))))).exists
  exact t₂.not_ge ((pow_le_pow_left₀
    (mul_nonneg hB.le (pow_nonneg (zero_lt_one.trans hq).le _)) (h _ t₁ le_rfl) 4).trans r)


variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

/-- Subdivide a continuum step h into t parts. The initial delay a
is any fixed number of coarse steps. -/
theorem Path.subdivide (b : Path K D Q f) (p : PositiveOn K D)
    {h : ℝ} (hh : 0 < h) {t : ℕ} (ht : 0 < t) (a : ℕ)
    (d : Antitone (fun i : ℕ => (16:ℝ)^(t*i) * stride K f (h*a + h*i) h)) :
    sparse K f (h/t) := by
  let A := (16:ℝ)^(t*0) * stride K f (h*a+h*(0:ℕ)) h
  refine ⟨A*16^(t*a),frequently_atTop.mpr ?_⟩
  intro n
  have v : n ≤ t*(a+n) := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ ht)
  refine ⟨t*(a+n),v,?_⟩
  have u : h/t*(↑(t*(a+n):ℕ):ℝ) = h*a + h*n := by
    rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity),Nat.cast_add,mul_add]
  rw [u]
  have c := b.stride_mono p (show 0 ≤ h*a+h*n by positivity) (show 0 ≤ h/t by positivity) ht
  dsimp only at c
  rw [Nat.cast_one,one_mul,mul_div_cancel₀ _ (by positivity : (t:ℝ) ≠ 0)] at c
  apply c.trans
  have e : A*16^(t*a)*(1/16:ℝ)^(t*(a+n)) = A / 16^(t*n) := by
    rw [Nat.mul_add,one_div,inv_pow,pow_add]
    field_simp
  rw [e,le_div_iff₀ (by positivity),mul_comm]
  exact d (Nat.zero_le n)


/-- Rational resampling from moving endpoint data. The limiting
path need not obey a quantitative convergence bound. -/
theorem Path.sparse_of_endpoint {ι : Type*} {l : Filter ι} {M : ι → ℕ} {z : ι → ℕ → ℝ}
    (b : Path K D Q f) (p : PositiveOn K D) {h : ℝ} (hh : 0 < h)
    {t : ℕ} (ht : 0 < t) (a : ℕ)
    (v : ∀ i, Tendsto (fun x => z x i) l (𝓝 (stride K f (h*a+h*i) h)))
    (u : ∀ᶠ x in l, Segment (z x) (M x)) (g : Tendsto M l atTop)
    {A : ℝ} (e : ∃ᶠ x in l, ((16:ℝ)^(t*M x) * z x (M x))^4 ≤ A) :
    sparse K f (h/t) :=
  b.subdivide p hh ht a (endpoint_antitone
    (fun i => b.stride_positive p (by positivity) hh.le) v u g e)


end
end Theory.WilsonHankel
