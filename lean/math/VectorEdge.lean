import math.WeakEdge

/-!
# Norm boundary values for transport systems

The vertical derivative can involve several differentiated tests.
Any polynomial estimate shared by those terms improves to a uniform
Lipschitz estimate in the square root of the depth. This gives norm
limits even for Hilbert-space-valued integrals.
-/
namespace Theory.VectorEdge
open Set Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem barrier {m : ℕ} {x : ℝ} (hx : 0 < x) (C K : ℝ) :
    HasDerivAt (fun y : ℝ => K-C/y^(m+1)) (C*(m+1:ℝ)/x^(m+2)) x := by
  have h := ((hasDerivAt_const x C).div ((hasDerivAt_id' x).pow (m+1))
    (show x^(m+1) ≠ 0 by positivity)).const_sub K
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,zero_mul,zero_sub,neg_div,neg_neg]
  rw [pow_succ x (m+1),pow_succ x m]
  field_simp

theorem improve {f g : ℝ → E} {t C : ℝ} {m : ℕ} (p : 0 < t) (q : t ≤ 1) (c : 0 ≤ C)
    (h : ∀ x ∈ Icc t 1, HasDerivAt f (g x) x)
    (u : ∀ x ∈ Icc t 1, ‖g x‖ * x^(m+2) ≤ C) :
    ‖f t‖*t^(m+1) ≤ ‖f 1‖ + C := by
  let K := C/t^(m+1)
  have x (y : ℝ) (hy : y ∈ Icc t 1) := barrier (m := m) (p.trans_le hy.1) C K
  have w := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun y => f y - f t) (a := t) (b := 1)
    (fun y hy => ((h y hy).sub_const _).continuousAt.continuousWithinAt)
    (fun y hy => ((h y (Ico_subset_Icc_self hy)).sub_const _).hasDerivWithinAt)
    (B := fun y => K-C/y^(m+1)) (by simp [K])
    (fun y hy => (x y hy).continuousAt.continuousWithinAt)
    (fun y hy => (x y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (fun y hy => by
      have r := p.trans_le hy.1
      exact (le_div_iff₀ (by positivity)).mpr ((u y (Ico_subset_Icc_self hy)).trans
        (by nlinarith only [mul_nonneg c (Nat.cast_nonneg (α := ℝ) m)])))
    (right_mem_Icc.mpr q)
  have j : ‖f t‖ ≤ ‖f 1‖+K := (norm_le_norm_add_norm_sub _ _).trans
    (add_le_add le_rfl (w.trans (sub_le_self _ (by positivity))))
  apply (mul_le_mul_of_nonneg_right j (pow_pos p _).le).trans
  rw [add_mul,show K*t^(m+1) = C from div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ p.le q)) le_rfl

variable {X : Type*} [TopologicalSpace X] {J D : X → ℝ → E}

def Control (J : X → ℝ → E) (n : ℕ) : Prop :=
  ∃ A : X → ℝ, Continuous A ∧ ∀ p, 0 ≤ A p ∧
    ∀ x : ℝ, 0 < x → x ≤ 1 → ‖J p x‖ * x^n ≤ A p

def Equation (J D : X → ℝ → E) : Prop :=
  ∀ p x, 0 < x → x ≤ 1 → HasDerivAt (J p) ((2*x:ℝ) • D p x) x

def System (J D : X → ℝ → E) : Prop := ∀ n, Control J n → Control D n

theorem reduce (h : Equation J D) (v : System J D) (m : ℕ) (b : Control J (m+2)) :
    Control J (m+1) := by
  obtain ⟨B,c,q⟩ := v _ b
  obtain ⟨A,e,u⟩ := b
  refine ⟨fun p => A p + 2*B p,e.add (continuous_const.mul c),
    fun p => ⟨add_nonneg (u p).1 (mul_nonneg zero_le_two (q p).1),fun t ht qt => ?_⟩⟩
  have w := (u p).2 1 zero_lt_one le_rfl
  rw [one_pow,mul_one] at w
  refine le_trans (improve ht qt (mul_nonneg zero_le_two (q p).1)
    (fun x hx => h p x (ht.trans_le hx.1) hx.2) ?_) (add_le_add w le_rfl)
  intro x hx
  have a := ht.trans_le hx.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have j := mul_le_of_le_one_right (norm_nonneg (D p x)) hx.2
  linarith only [(q p).2 x a hx.2,mul_le_mul_of_nonneg_right j (pow_pos a (m+2)).le]

theorem first (h : Equation J D) (v : System J D) {m : ℕ} (b : Control J m) : Control J 1 := by
  induction m with
  | zero =>
    obtain ⟨A,e,u⟩ := b
    refine ⟨A,e,fun p => ⟨(u p).1,fun t ht qt => ?_⟩⟩
    simpa only [pow_one,pow_zero,mul_one] using
      (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_pos ht 0).le) qt).trans
        ((u p).2 t ht qt)
  | succ m ih =>
    cases m with
    | zero => exact b
    | succ n => exact ih (reduce h v n b)

def Rate (J : X → ℝ → E) (L : X → E) : Prop :=
  ∃ A : X → ℝ, Continuous A ∧ ∀ p, 0 ≤ A p ∧
    ∀ x : ℝ, 0 < x → x ≤ 1 → dist (L p) (J p x) ≤ A p * Real.sqrt x

theorem limit_aux [CompleteSpace E] (h : Equation J D) (v : System J D)
    {m : ℕ} (b : Control J m) :
    ∃ A : X → ℝ, Continuous A ∧ ∀ p, 0 ≤ A p ∧ ∃ w,
      Tendsto (J p) (𝓝[>] 0) (𝓝 w) ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
        dist w (J p x) ≤ A p*x := by
  obtain ⟨A,e,u⟩ := v 1 (first h v b)
  refine ⟨fun p => 2*A p,continuous_const.mul e,fun p => ⟨mul_nonneg zero_le_two (u p).1,?_⟩⟩
  let K : NNReal := ⟨2*A p,mul_nonneg zero_le_two (u p).1⟩
  have i : LipschitzOnWith K (J p) (Ioc 0 1) := by
    apply (convex_Ioc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x (hx : x ∈ Ioc (0:ℝ) 1) => (h p x hx.1 hx.2).hasDerivWithinAt)
    intro x hx
    change ‖(2*x:ℝ) • D p x‖ ≤ 2*A p
    have j := (u p).2 x hx.1 hx.2
    rw [pow_one] at j
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos zero_lt_two hx.1)]
    linarith only [j]
  have v₀ : Cauchy (𝓝[>] (0:ℝ)) := cauchy_nhds.mono nhdsWithin_le_nhds
  have a : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioc 0 1 := Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨w,l⟩ := cauchy_map_iff_exists_tendsto.mp
    (v₀.map_of_le i.uniformContinuousOn (le_principal_iff.mpr a))
  refine ⟨w,l,fun x hx q => ?_⟩
  have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have g := (t.dist (tendsto_const_nhds (x := x))).const_mul (K:ℝ)
  rw [dist_zero_left,Real.norm_eq_abs,abs_of_pos hx] at g
  exact le_of_tendsto_of_tendsto (l.dist tendsto_const_nhds) g
    (a.mono fun y hy => i.dist_le_mul _ hy _ ⟨hx,q⟩)

omit [NormedSpace ℝ E] in
theorem sum_system {ι : Type} [Fintype ι] [NormedSpace ℂ E] (v : ι → ℂ)
    (P : ι → X → X) (c : ∀ i, Continuous (P i)) (J : X → ℝ → E) :
    System J (fun p x => ∑ i, v i • J (P i p) x) := by
  rintro n ⟨A,e,u⟩
  refine ⟨fun p => ∑ i, ‖v i‖ * A (P i p),
    continuous_finsetSum _ (fun i _ => continuous_const.mul (e.comp (c i))),fun p => ⟨?_,?_⟩⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (u _).1
  intro x hx q
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_pos hx n).le).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((u _).2 x hx q) (norm_nonneg _)

theorem limit {ι : Type} [Fintype ι] [NormedSpace ℂ E] [CompleteSpace E]
    {F : X → ℝ → E} {m : ℕ} (b : Control F m) (v : ι → ℂ)
    (P : ι → X → X) (c : ∀ i, Continuous (P i))
    (h : ∀ p y, 0 < y → y ≤ 1 →
      HasDerivAt (F p) (∑ i, v i • F (P i p) y) y) :
    ∃ L : X → E, Rate F L ∧ ∀ p, Tendsto (F p) (𝓝[>] 0) (𝓝 (L p)) := by
  let J (p : X) (x : ℝ) := F p (x^2)
  have k : Equation J (fun p x => ∑ i, v i • J (P i p) x) := by
    intro p x hx ex
    have u := (h p (x^2) (by positivity) (pow_le_one₀ hx.le ex)).scomp (h := fun y => y^2) x
      ((hasDerivAt_id' x).pow 2)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at u
    exact u
  have j : Control J (2*m) := by
    obtain ⟨A,e,u⟩ := b
    refine ⟨A,e,fun p => ⟨(u p).1,fun x hx q => ?_⟩⟩
    rw [pow_mul]
    exact (u p).2 _ (by positivity) (pow_le_one₀ hx.le q)
  obtain ⟨A,e,u⟩ := limit_aux k (sum_system v P c J) j
  choose L l q using fun p => (u p).2
  refine ⟨L,⟨A,e,fun p => ⟨(u p).1,fun x hx a => ?_⟩⟩,fun p => ?_⟩
  · have b := q p (Real.sqrt x) (Real.sqrt_pos.mpr hx) (by simpa using Real.sqrt_le_sqrt a)
    simpa only [J,Real.sq_sqrt hx.le] using b
  have t : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with y hy using Real.sqrt_pos.mpr hy
  apply ((l p).comp t).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply,J,Real.sq_sqrt (le_of_lt (show 0 < y from hy))]

variable {L : X → E}

omit [NormedSpace ℝ E] in
theorem Rate.continuous (a : Rate J L)
    (c : ∀ y : ℝ, 0 < y → y ≤ 1 → Continuous (fun p => J p y)) : Continuous L := by
  obtain ⟨A,e,u⟩ := a
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun ε h => ?_
  have b : Tendsto (fun y : ℝ => (A p+1)*Real.sqrt y) (𝓝[>] 0) (𝓝 0) := by
    have v := ((Real.continuous_sqrt.tendsto 0).const_mul (A p+1)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using v
  obtain ⟨y,hy,q⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (b.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  filter_upwards [(e.tendsto p).eventually_lt_const (lt_add_one (A p)),
    Metric.tendsto_nhds.mp ((c y hy.1 hy.2).tendsto p) (ε/3) (by positivity)] with r hr kr
  have g := (u r).2 y hy.1 hy.2
  have j := (u p).2 y hy.1 hy.2
  have v := mul_le_mul_of_nonneg_right hr.le (Real.sqrt_nonneg y)
  have w := mul_le_mul_of_nonneg_right (lt_add_one (A p)).le (Real.sqrt_nonneg y)
  change dist (L r) (L p) < ε
  rw [dist_comm (L p)] at j
  exact lt_of_le_of_lt (dist_triangle4 (L r) (J r y) (J p y) (L p))
    (by linarith only [g,j,v,w,q,kr])

omit [NormedSpace ℝ E] in
theorem Rate.tendsto {α : Type*} {l : Filter α} {f : α → X} {p : X} {y : α → ℝ}
    (a : Rate J L) (c : Continuous L) (u : Tendsto f l (𝓝 p)) (b : Tendsto y l (𝓝[>] 0)) :
    Tendsto (fun i => J (f i) (y i)) l (𝓝 (L p)) := by
  obtain ⟨A,e,h⟩ := a
  have d : Tendsto (fun i => J (f i) (y i) - L (f i)) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,← dist_eq_norm]
    have m := ((e.tendsto p).comp u).mul ((Real.continuous_sqrt.tendsto 0).comp
      (b.mono_right nhdsWithin_le_nhds))
    rw [Real.sqrt_zero,mul_zero] at m
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ m
    filter_upwards [b.eventually (show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioc 0 1 from
      Ioc_mem_nhdsGT zero_lt_one)] with i hi
    rw [dist_comm]
    exact (h _).2 _ hi.1 hi.2
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using d.add ((c.tendsto p).comp u)

end
end Theory.VectorEdge
