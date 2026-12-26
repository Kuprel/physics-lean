import math.WilsonStaircase
import math.WilsonScaleStep

/-!
# The lattice string tension at weak coupling

Let P be any infinite-volume limit of the Wilson theory on ℤ^d, d ≥ 3, with a compact gauge group
and a unitary representation ρ of dimension N. The weight is exp(-β ∑ (1 - Re tr ρ(plaquette)/N)),
and l = N²/β. `mean P R T` is the mean of the normalized R × T Wilson loop. It does not depend on
the place and the plane of the loop (`Limit.any_loop`).

* `drift_near`: observables with the same charges have drifts in time which differ by at most their
  distance.
* `stair_root`: a staircase is close to the straight line, up to small loops.
* `Limit.loss`: 1 - mean satisfies all hypotheses of `math.WilsonScaleStep`.

`math.WilsonWeakTension` draws the conclusions, and `math.WilsonPerimeter` improves them.
-/

set_option autoImplicit false

namespace Theory.WilsonTension
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonWords Theory.WilsonPathStep Theory.WilsonStairs Theory.WilsonStaircase
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## Mean square norms -/

section
variable {Ω F : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [CompactSpace Ω] [IsProbabilityMeasure P] in
theorem real_int [CompactSpace Ω] [IsFiniteMeasure P] {f : Ω → ℝ} (h : Continuous f) :
    Integrable f P := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Minkowski's inequality for two functions. -/
theorem root_add {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    √(∫ x, (f x + g x)^2 ∂P) ≤ √(∫ x, f x^2 ∂P) + √(∫ x, g x^2 ∂P) := by
  have i1 : Integrable (fun x => f x^2) P := real_int (by fun_prop)
  have i2 : Integrable (fun x => g x^2) P := real_int (by fun_prop)
  have i3 : Integrable (fun x => f x * g x) P := real_int (by fun_prop)
  set A := ∫ x, f x^2 ∂P with hA
  set B := ∫ x, g x^2 ∂P with hB
  set D := ∫ x, f x * g x ∂P with hD
  have a0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have b0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  have e (t : ℝ) : ∫ x, (t * f x + g x)^2 ∂P = A * (t*t) + 2*D*t + B := by
    have p (x : Ω) : (t * f x + g x)^2 = t^2 * f x^2 + 2*t * (f x * g x) + g x^2 := by ring
    have j : Integrable (fun x => t^2 * f x^2 + 2*t * (f x * g x)) P :=
      (i1.const_mul _).add (i3.const_mul _)
    simp only [p]
    rw [integral_add j i2,integral_add (i1.const_mul _) (i3.const_mul _),integral_const_mul,
      integral_const_mul]
    ring
  have d := discrim_le_zero (a := A) (b := 2*D) (c := B) fun t => by
    rw [← e t]
    exact integral_nonneg fun x => sq_nonneg _
  have c : D ≤ √A * √B := by
    rw [← Real.sqrt_mul a0]
    refine Real.le_sqrt_of_sq_le ?_
    unfold discrim at d
    linarith only [d]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have o := e 1
  simp only [one_mul,mul_one] at o
  rw [o,add_sq,Real.sq_sqrt a0,Real.sq_sqrt b0]
  linarith only [c]

theorem root_sum {I : Type} (s : Finset I) {f : I → Ω → ℝ} (h : ∀ i, Continuous (f i)) :
    √(∫ x, (∑ i ∈ s, f i x)^2 ∂P) ≤ ∑ i ∈ s, √(∫ x, f i x^2 ∂P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (root_add (h i) (continuous_finsetSum _ fun j _ => h j)).trans
      (add_le_add le_rfl ih)

variable [NormedAddCommGroup F]

/-- The root of the mean square norm. -/
def root (P : Measure Ω) (f : Ω → F) : ℝ := √(∫ x, ‖f x‖^2 ∂P)

theorem root_le {I : Type} (s : Finset I) {f : Ω → F} {g : I → Ω → ℝ} (hf : Continuous f)
    (h : ∀ i, Continuous (g i)) (k : ∀ x, ‖f x‖ ≤ ∑ i ∈ s, g i x) :
    root P f ≤ ∑ i ∈ s, √(∫ x, g i x^2 ∂P) := by
  refine le_trans (Real.sqrt_le_sqrt (integral_mono (real_int (by fun_prop)) (real_int ?_)
    fun x => ?_)) (root_sum s h)
  · exact (continuous_finsetSum _ fun j _ => h j).pow 2
  exact pow_le_pow_left₀ (norm_nonneg _) (k x) 2

end

/-! ## Wilson loops -/

section
variable [Extra]
variable {G N : Type} [Group G]

theorem path_turn (σ : Equiv.Perm Axis) (a : Axis) (y : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    path a y n (turn σ x) = path (σ.symm a) (y ∘ σ) n x := by
  have u (n : ℕ) : (y + n • unit a) ∘ σ = y ∘ σ + n • unit (σ.symm a) := by
    funext j
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,unit,Pi.single_apply,
      Equiv.eq_symm_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih,← u]
    rfl

theorem loop_turn (σ : Equiv.Perm Axis) (a j : Axis) (y : Axis → ℤ) (r T : ℕ) (x : Cell → G) :
    loop a j y r T (turn σ x) = loop (σ.symm a) (σ.symm j) (y ∘ σ) r T x := by
  have u (a : Axis) (n : ℕ) : (y + n • unit a) ∘ σ = y ∘ σ + n • unit (σ.symm a) := by
    funext j
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,unit,Pi.single_apply,
      Equiv.eq_symm_apply]
  simp only [loop,path_turn,u]

theorem loop_shift (a j : Axis) (y b : Axis → ℤ) (r T : ℕ) (x : Cell → G) :
    loop a j y r T (shift b x) = loop a j (y+b) r T x := by
  simp only [loop,path_shift,add_right_comm]

theorem loop_flip (a j : Axis) (y : Axis → ℤ) (r T : ℕ) (x : Cell → G) :
    loop j a y T r x = (loop a j y r T x)⁻¹ := by
  simp only [loop]
  group

theorem axes {a j : Axis} (h : j ≠ a) : ∃ σ : Equiv.Perm Axis, σ.symm 0 = a ∧ σ.symm 1 = j := by
  let k := Equiv.swap 0 a j
  have k0 : k ≠ 0 := fun e => h (by
    have := congrArg (Equiv.swap 0 a) e
    simpa [k] using this)
  refine ⟨((Equiv.swap 1 k).trans (Equiv.swap 0 a)).symm,?_,?_⟩
  · change Equiv.swap 0 a (Equiv.swap 1 k 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne axis10.symm k0.symm,Equiv.swap_apply_left]
  change Equiv.swap 0 a (Equiv.swap 1 k 1) = j
  rw [Equiv.swap_apply_left]
  simp [k]

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

variable (R) in
/-- The mean of the normalized Wilson loop with r links in the direction 1 and T links in the
direction 0. -/
def mean (P : Measure (Cell → G)) (r T : ℕ) : ℝ := ∫ x, R.trace (loop 0 1 0 r T x) ∂P

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty N] in
theorem loop_trace_cont (a j : Axis) (y : Axis → ℤ) (r T : ℕ) :
    Continuous fun x : Cell → G => R.trace (loop a j y r T x) :=
  R.cont_trace.comp (loop_cont a j y r T)

omit [Nonempty N] in
/-- The mean of a loop does not depend on its place and its plane. -/
theorem _root_.Theory.WilsonVacuum.Limit.any_loop (h : Limit R ν β P) {a j : Axis} (k : j ≠ a)
    (y : Axis → ℤ) (r T : ℕ) : ∫ x, R.trace (loop a j y r T x) ∂P = mean R P r T := by
  obtain ⟨σ,s0,s1⟩ := axes k
  have m := mean_real (h.translate y) (loop_trace_cont (R := R) a j 0 r T)
  have t := mean_real (h.turn σ) (loop_trace_cont (R := R) 0 1 0 r T)
  simp only [loop_shift,zero_add] at m
  simp only [loop_turn,s0,s1] at t
  rw [m,mean,← t]
  rfl

omit [Nonempty N] in
theorem _root_.Theory.WilsonVacuum.Limit.mean_symm (h : Limit R ν β P) (r T : ℕ) :
    mean R P r T = mean R P T r := by
  rw [← h.any_loop (a := 1) (j := 0) axis10.symm 0 r T,mean]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [loop_flip,R.inverse]

/-! ## The straight line -/

variable (R) in
/-- The observable of a straight line with r links. -/
def straight (r : ℕ) (x : Cell → G) : Matrix N N ℂ := R.ρ (hol (stair (fun _ => 0) r) x)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N] in
theorem hol_straight (r : ℕ) (x : Cell → G) :
    hol (stair (fun _ => 0) r) x = path 1 0 r x := by
  rw [hol_stair,track_flat,rise_zero,rise_zero,spot_zero]
  simp

/-- The links of the straight line and of a family of staircases. -/
def links {Γ : Type} [Fintype Γ] (l : Γ → List Step) : Finset Cell :=
  Finset.univ.biUnion fun γ => names (l γ)

theorem mem_links {Γ : Type} [Fintype Γ] {l : Γ → List Step} (γ : Γ) {a : Step} (h : a ∈ l γ) :
    a.1 ∈ links l :=
  Finset.mem_biUnion.mpr ⟨γ,Finset.mem_univ γ,by
    rw [names,List.mem_toFinset]
    exact List.mem_map_of_mem h⟩

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Nonempty N] in
theorem straight_charged (r : ℕ) (E : Finset Cell) (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0)
    (s : ∀ a ∈ stair (fun _ => 0) r, a.1 ∈ E) :
    Charged R E (spot 0 0) (spot r 0) (straight R r) := by
  have c := average_charged R hE (spot_time 0 0) (spot_time r 0) (fun _ : Unit => 1)
    (l := fun _ => stair (fun _ => 0) r) (fun _ => stair_route (fun _ => 0) r) fun _ => s
  have e : average R (fun _ : Unit => 1) (fun _ => stair (fun _ => 0) r) = straight R r := by
    funext x
    simp [WilsonPathStep.average,straight]
  rwa [e] at c

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Nonempty N] in
/-- The straight line with its own links. -/
theorem straight_own (r : ℕ) :
    ∃ E : Finset Cell, Charged R E (spot 0 0) (spot r 0) (straight R r) :=
  ⟨names (stair (fun _ => 0) r),straight_charged r _ (fun e he => stair_base (by
    rwa [names,List.mem_toFinset] at he)) fun a ha => by
      rw [names,List.mem_toFinset]
      exact List.mem_map_of_mem ha⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The change of a straight line in time is a Wilson loop. -/
theorem straight_loop (r n : ℕ) (x : Cell → G) :
    ‖straight R r (carry n x) - straight R r x‖^2 =
      2 * Fintype.card N * (1 - R.trace (loop 0 1 0 r n x)) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have e : hol (stair (fun _ => 0) r) (carry n x) * (hol (stair (fun _ => 0) r) x)⁻¹ =
      loop 0 1 0 r n x := by
    rw [hol_straight,hol_straight,carry,path_regauge,path_shift,loop,zero_add]
  rw [← e,cost_norm]
  unfold straight
  field_simp

omit [Extra] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem loop_dist (g : G) : ‖R.ρ g - 1‖^2 = 2 * Fintype.card N * (1 - R.trace g) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have a := cost_norm R g 1
  rw [inv_one,mul_one,map_one] at a
  rw [a]
  field_simp

/-- One minus the mean loop. -/
def lack (R : Colour G N) (P : Measure (Cell → G)) (r T : ℕ) : ℝ := 1 - mean R P r T

omit [IsTopologicalGroup G] [T2Space G] [Nonempty N] in
theorem mean_loss [IsProbabilityMeasure P] {g : (Cell → G) → G}
    (hg : Continuous fun x => R.trace (g x)) :
    ∫ x, 2 * Fintype.card N * (1 - R.trace (g x)) ∂P =
      2 * Fintype.card N * (1 - ∫ x, R.trace (g x) ∂P) := by
  rw [integral_const_mul,integral_sub (integrable_const _) (real_int hg),integral_const,
    probReal_univ,one_smul]

omit [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem straight_drift (h : Limit R ν β P) (r n : ℕ) :
    drift P (straight R r) n = 2 * Fintype.card N * lack R P r n := by
  have hp := h.prob
  simp only [drift,straight_loop]
  exact mean_loss (loop_trace_cont 0 1 0 r n)

omit [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem lack_nonneg (h : Limit R ν β P) (r n : ℕ) : 0 ≤ lack R P r n := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have a : 0 ≤ drift P (straight R r) n := integral_nonneg fun x => sq_nonneg _
  rw [straight_drift h] at a
  exact nonneg_of_mul_nonneg_right a (by positivity)

/-- The mean loop is the correlation of the straight line, divided by N. -/
theorem straight_corr (h : Limit R ν β P) (r n : ℕ) :
    corr P (straight R r) n = Fintype.card N * mean R P r n := by
  have hp := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨E,c⟩ := straight_own (R := R) r
  have a := drift_eq c h n
  have z : corr P (straight R r) 0 = Fintype.card N := by
    simp only [corr,carry_zero,real_inner_self_eq_norm_sq,straight,norm_sq]
    simp
  rw [straight_drift h,z,lack] at a
  linarith only [a]

/-- The mean loops with a fixed side have a positive quadratic form. -/
theorem mean_form (h : Limit R ν β P) (hb : 0 ≤ β) (r : ℕ) : Form (mean R P r) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨E,k⟩ := straight_own (R := R) r
  intro c d n
  have a := k.form h hb c d n
  simp only [straight_corr h] at a
  refine nonneg_of_mul_nonneg_right (a.trans_eq ?_) n0
  ring

omit [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem mean_le (h : Limit R ν β P) (r n : ℕ) : mean R P r n ≤ 1 := by
  have := lack_nonneg h r n
  unfold lack at this
  linarith only [this]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem mean_zero (h : Limit R ν β P) (r : ℕ) : mean R P r 0 = 1 := by
  have hp := h.prob
  have e (x : Cell → G) : loop 0 1 0 r 0 x = 1 := by simp [loop,path]
  simp only [mean,e,R.identity]
  simp

/-! ## The mean of the staircases -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [BorelSpace G] [Nonempty N] in
theorem root_drift (P : Measure (Cell → G)) (A : (Cell → G) → Matrix N N ℂ) (n : ℕ) :
    root P (fun x => A (carry n x) - A x) = √(drift P A n) := rfl

omit [DecidableEq N] in
/-- The overlap of a family with uniform weights. -/
theorem overlap_le {Γ : Type} [Fintype Γ] [Nonempty Γ] {b : ℝ} (hb : 0 < b) {l : Γ → List Step}
    {M B : ℝ} (hM : ∀ γ δ, ((common (l γ) (l δ)).card : ℝ) ≤ M)
    (hB : ∀ γ, ∑ δ, ((common (l γ) (l δ)).card : ℝ) ≤ Fintype.card Γ * B)
    (small : 2*Fintype.card N/b * M ≤ 1) :
    overlap N b (fun _ => (Fintype.card Γ : ℝ)⁻¹) l ≤ Real.exp 1 * (2*Fintype.card N/b) * B := by
  have g0 : 0 < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set κ : ℝ := 2*Fintype.card N/b with hκ
  have k0 : 0 ≤ κ := by positivity
  have t (n : ℕ) (hn : (n:ℝ) ≤ M) : (1 + κ)^n - 1 ≤ Real.exp 1 * κ * n := by
    have a : (1+κ)^n ≤ Real.exp (κ*n) := by
      rw [mul_comm,Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp κ]) n
    have c : κ*n ≤ 1 := (mul_le_mul_of_nonneg_left hn k0).trans small
    have d : Real.exp (κ*n) - 1 ≤ κ*n * Real.exp (κ*n) := by
      have p := Real.add_one_le_exp (-(κ*n))
      have q := mul_le_mul_of_nonneg_right p (Real.exp_pos (κ*n)).le
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at q
      linarith only [q]
    have f : κ*n * Real.exp (κ*n) ≤ κ*n * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr c) (by positivity)
    linarith only [a,d,f]
  calc overlap N b (fun _ => (Fintype.card Γ : ℝ)⁻¹) l ≤ ∑ γ, ∑ δ, (Fintype.card Γ : ℝ)⁻¹ *
        (Fintype.card Γ : ℝ)⁻¹ * (Real.exp 1 * κ * (common (l γ) (l δ)).card) :=
        Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun δ _ =>
          mul_le_mul_of_nonneg_left (t _ (hM γ δ)) (by positivity)
    _ ≤ ∑ _γ : Γ, (Fintype.card Γ : ℝ)⁻¹ * (Real.exp 1 * κ * B) := by
        refine Finset.sum_le_sum fun γ _ => ?_
        rw [← Finset.mul_sum,← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB γ) (by positivity))
          (by positivity)).trans_eq ?_
        field_simp
    _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel_left₀ g0.ne']

/-- One link in time. -/
theorem lack_one (h : Limit R ν β P) (hb : 0 < β) (r : ℕ)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) :
    lack R P r 1 ≤ Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * r := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let l (_ : Unit) := stair (fun _ => 0) r
  have k : 2*(Fintype.card N : ℝ)/(β/Fintype.card N) = 2 * ((Fintype.card N : ℝ)^2/β) := by
    field_simp
  have cm : ((common (l ()) (l ())).card : ℝ) ≤ r := by
    have a := common_stair (fun _ => 0) (fun _ => 0) r
    have b : shared r (fun _ => 0) (fun _ => 0) = r := by simp [shared]
    exact_mod_cast a.trans_eq b
  have o := overlap_le (N := N) (Γ := Unit) (b := β/Fintype.card N) (by positivity) (l := l)
    (M := r) (B := r) (fun _ _ => cm) (fun _ => by simpa using cm) (by
      rw [k]
      have : 0 ≤ (Fintype.card N : ℝ)^2/β * r := by positivity
      linarith only [small,this])
  have s := h.average_step hb (E := links l) (fun e he => by
      obtain ⟨γ,_,q⟩ := Finset.mem_biUnion.mp he
      exact stair_base (by rwa [names,List.mem_toFinset] at q)) (spot_time 0 0) (spot_time r 0)
    (p := fun _ => (Fintype.card Unit : ℝ)⁻¹) (fun _ => by positivity) (l := l)
    (fun _ => stair_route (fun _ => 0) r) (fun γ a ha => mem_links γ ha) fun _ => stair_nodup _ r
  have e : average R (fun _ : Unit => (Fintype.card Unit : ℝ)⁻¹) l = straight R r := by
    funext x
    simp [WilsonPathStep.average,straight,l]
  rw [e,straight_drift h] at s
  rw [k] at o
  have q := s.trans (mul_le_mul_of_nonneg_left o n0.le)
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*(Fintype.card N : ℝ) by positivity)
  linarith only [q]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Charged.sub {E : Finset Cell} {u v : Axis → ℤ} {A B : (Cell → G) → Matrix N N ℂ}
    (a : Charged R E u v A) (b : Charged R E u v B) : Charged R E u v (A - B) where
  cont := a.cont.sub b.cont
  base := a.base
  start := a.start
  stop := a.stop
  uses x y h := by simp only [Pi.sub_apply,a.uses x y h,b.uses x y h]
  gauge h x := by simp only [Pi.sub_apply,a.gauge,b.gauge,Matrix.mul_sub,Matrix.sub_mul]

omit [Nonempty N] in
theorem corr_le {E : Finset Cell} {u v : Axis → ℤ} {A : (Cell → G) → Matrix N N ℂ}
    (k : Charged R E u v A) (h : Limit R ν β P) (n : ℕ) : corr P A n ≤ corr P A 0 := by
  have a := drift_eq k h n
  have b : 0 ≤ drift P A n := integral_nonneg fun x => sq_nonneg _
  linarith only [a,b]

/-- Two observables with the same charges have drifts which differ by at most their distance. -/
theorem drift_near {E : Finset Cell} {u v : Axis → ℤ} {A B : (Cell → G) → Matrix N N ℂ}
    (a : Charged R E u v A) (b : Charged R E u v B) (h : Limit R ν β P) (hb : 0 ≤ β) (n : ℕ) :
    √(drift P A n) ≤ √(drift P B n) + √2 * root P (A - B) := by
  have hp := h.prob
  have ab := Charged.sub a b
  have fB := b.form h hb
  have fD := ab.form h hb
  have cc := carry_cont (G := G) n
  have ca := a.cont
  have cb := b.cont
  have cd := ab.cont
  have t : root P (fun x => A (carry n x) - A x) ≤ √(drift P B n) + √(drift P (A-B) n) := by
    refine le_trans ?_ (root_add (P := P) (f := fun x => ‖B (carry n x) - B x‖)
      (g := fun x => ‖(A-B) (carry n x) - (A-B) x‖) (by fun_prop) (by fun_prop))
    refine Real.sqrt_le_sqrt (integral_mono (real_int (by fun_prop)) (real_int (by fun_prop))
      fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have e : A (carry n x) - A x = (B (carry n x) - B x) + ((A-B) (carry n x) - (A-B) x) := by
      simp only [Pi.sub_apply]
      abel
    dsimp only
    rw [e]
    exact norm_add_le _ _
  rw [root_drift] at t
  refine t.trans (add_le_add le_rfl ?_)
  rw [root,← Real.sqrt_mul (by norm_num),drift_eq ab h]
  refine Real.sqrt_le_sqrt ?_
  have z : corr P (A-B) 0 = ∫ x, ‖(A-B) x‖^2 ∂P := by
    simp only [corr,carry_zero,real_inner_self_eq_norm_sq]
  rw [← z]
  linarith only [fD.nonneg n]

/-- **The comparison of a straight line with another observable** which has the same charges. -/
theorem compare {E : Finset Cell} {u v : Axis → ℤ} {A B : (Cell → G) → Matrix N N ℂ}
    (a : Charged R E u v A) (b : Charged R E u v B) (h : Limit R ν β P) (hb : 0 ≤ β) (n : ℕ) :
    √(drift P A n) ≤ √(n * drift P B 1) + √2 * root P (A - B) := by
  refine (drift_near a b h hb n).trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl)
  have fB := b.form h hb
  rw [drift_eq b h,drift_eq b h]
  linarith only [fB.linear n]

/-- The distance of one staircase from the straight line. -/
theorem stair_root (h : Limit R ν β P) (hb : 0 ≤ β) {J r : ℕ} (hr : 4 * 2^J ≤ r) (S U : ℕ) :
    √(∫ x, ‖R.ρ (hol (stair (height J r S U) r) x) - straight R r x‖^2 ∂P) ≤
      √(2*Fintype.card N) * (√(lack R P r (2^J)) +
        2 * ∑ j ∈ Finset.Ico 1 J, √(lack R P (2^(j+1)) (2^j))) := by
  have hp := h.prob
  have cρ := R.cont
  have mono2 (r : ℕ) : Monotone (lack R P r) := fun a b l =>
    sub_le_sub_left ((mean_form h hb r).antitone (mean_le h r) l) 1
  have mono1 (T : ℕ) : Monotone fun r => lack R P r T := fun a b l => by
    have m := mono2 T l
    simp only [lack] at m ⊢
    rwa [h.mean_symm a T,h.mean_symm b T]
  have zero (r : ℕ) : lack R P r 0 = 0 := by rw [lack,mean_zero h,sub_self]
  let g (i : ℕ) (x : Cell → G) : ℝ := ‖R.ρ (loop 2 1 (spot (mark J r U i) 0)
    (mark J r U (i+1) - mark J r U i) (S % 2^(rank J i)) x) - 1‖
  have cg (i : ℕ) : Continuous (g i) :=
    ((cρ.comp (loop_cont _ _ _ _ _)).sub continuous_const).norm
  have cs : Continuous fun x => R.ρ (hol (stair (height J r S U) r) x) - straight R r x :=
    (cρ.comp (hol_cont _)).sub (cρ.comp (hol_cont _))
  have a := root_le (P := P) (Finset.range (2*J+1)) cs cg (stair_flat R hr S U)
  have b (i : ℕ) : √(∫ x, g i x^2 ∂P) = √(2*Fintype.card N) *
      √(lack R P (mark J r U (i+1) - mark J r U i) (S % 2^(rank J i))) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    simp only [g,loop_dist]
    rw [mean_loss (loop_trace_cont _ _ _ _ _),h.any_loop axis21.symm]
    rfl
  refine a.trans ?_
  simp only [b]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  let f (i : ℕ) : ℝ := √(lack R P (mark J r U (i+1) - mark J r U i) (S % 2^(rank J i)))
  let w (j : ℕ) : ℝ := if j = 0 then 0 else √(lack R P (2^(j+1)) (2^j))
  have side (i : ℕ) (hi : i ≤ 2*J) (ne : i ≠ J) : f i ≤ w (rank J i) := by
    by_cases z : rank J i = 0
    · simp only [f,w,z,pow_zero,Nat.mod_one,zero,ite_true,Real.sqrt_zero]
      exact le_rfl
    simp only [f,w,ite_eq_right z]
    refine Real.sqrt_le_sqrt ((mono2 _ (Nat.mod_lt _ (by positivity)).le).trans
      (mono1 _ (mark_length hr U hi ne)))
  have mid : f J ≤ √(lack R P r (2^J)) := by
    have e : rank J J = J := by unfold rank; omega
    simp only [f,e]
    exact Real.sqrt_le_sqrt ((mono2 _ (Nat.mod_lt _ (by positivity)).le).trans
      (mono1 _ ((Nat.sub_le _ _).trans (mark_le hr U _))))
  have ws : ∑ j ∈ Finset.range J, w j =
      ∑ j ∈ Finset.Ico 1 J, √(lack R P (2^(j+1)) (2^j)) := by
    rcases Nat.eq_zero_or_pos J with z | z
    · subst z; simp
    rw [Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot z]
    simp only [w,ite_true,zero_add]
    refine Finset.sum_congr rfl fun j hj => ite_eq_right ?_
    have := (Finset.mem_Ico.mp hj).1
    omega
  change ∑ i ∈ Finset.range (2*J+1), f i ≤ _
  rw [show 2*J+1 = J + (J+1) by ring,Finset.sum_range_add,Finset.sum_range_succ',add_zero]
  have left : ∑ i ∈ Finset.range J, f i ≤ ∑ j ∈ Finset.range J, w j :=
    Finset.sum_le_sum fun i hi => by
      have hi := Finset.mem_range.mp hi
      have q := side i (by omega) (by omega)
      rwa [show rank J i = i by unfold rank; omega] at q
  have right : ∑ i ∈ Finset.range J, f (J+(i+1)) ≤ ∑ j ∈ Finset.range J, w j := by
    rw [← Finset.sum_range_reflect w J]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have q := side (J+(i+1)) (by omega) (by omega)
    rwa [show rank J (J+(i+1)) = J-1-i by unfold rank; omega] at q
  rw [ws] at left right
  linarith only [left,right,mid]

/-- **All facts used in the induction over scales.** -/
theorem _root_.Theory.WilsonVacuum.Limit.loss (h : Limit R ν β P) (hb : 0 < β) :
    WilsonScaleStep.Loss ((Fintype.card N : ℝ)^2/β) (lack R P) where
  pos := by positivity
  right r := fun a b l => sub_le_sub_left ((mean_form h hb.le r).antitone (mean_le h r) l) 1
  left T := fun a b l => by
    have m := sub_le_sub_left ((mean_form h hb.le T).antitone (mean_le h T) l) 1
    simp only [lack]
    rwa [h.mean_symm a T,h.mean_symm b T]
  linear r T := by
    have a := (mean_form h hb.le r).linear T
    rwa [mean_zero h] at a
  one r s := lack_one h hb r s
  split J r T hr hT s := by
    have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hp := h.prob
    let Γ := Fin (2^J) × Fin (2^J)
    have : Nonempty Γ := ⟨(⟨0,by positivity⟩,⟨0,by positivity⟩)⟩
    have gc : (Fintype.card Γ : ℝ) = 2^J * 2^J := by simp [Γ]
    have g0 : 0 < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let l (γ : Γ) := stair (height J r γ.1 γ.2) r
    let l' (γ : Option Γ) := γ.elim (stair (fun _ => 0) r) l
    have hE : ∀ e ∈ links l', e.1 0 = 0 ∧ e.2 ≠ 0 := by
      intro e he
      obtain ⟨γ,_,q⟩ := Finset.mem_biUnion.mp he
      rw [names,List.mem_toFinset] at q
      rcases γ with _ | γ
      · exact stair_base q
      exact stair_base q
    have route (γ : Γ) : Route (spot 0 0) (l γ) (spot r 0) := by
      have q := stair_route (height J r γ.1 γ.2) r
      rwa [height_zero,height_end] at q
    have inE (γ : Γ) (a : Step) (ha : a ∈ l γ) : a.1 ∈ links l' := mem_links (some γ) ha
    let p (_ : Γ) : ℝ := (Fintype.card Γ : ℝ)⁻¹
    have ps : ∑ γ, p γ = 1 := by
      simp only [p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ g0.ne'
    have cA := average_charged R hE (spot_time 0 0) (spot_time r 0) p route inE
    have cL := straight_charged (R := R) r (links l') hE fun a ha => mem_links none ha
    have st := h.average_step hb hE (spot_time 0 0) (spot_time r 0) (p := p)
      (fun _ => by positivity) route inE fun γ => stair_nodup _ r
    have k : 2*(Fintype.card N : ℝ)/(β/Fintype.card N) = 2 * ((Fintype.card N : ℝ)^2/β) := by
      field_simp
    have o := overlap_le (N := N) (b := β/Fintype.card N) (by positivity) (l := l) (M := 2*r)
      (B := r/2^J + 4*J) (fun γ δ => by
        have a := (common_stair (height J r γ.1 γ.2) (height J r δ.1 δ.2) r).trans
          (shared_le hr γ.1 γ.2 _)
        exact_mod_cast a) (fun γ => by
        have a : ∑ δ : Γ, (common (l γ) (l δ)).card ≤ 2^J * r + 2^J * (2^J * (4*J)) := by
          refine le_trans (Finset.sum_le_sum fun δ _ => common_stair _ _ r) ?_
          refine le_trans (le_of_eq ?_) (shared_sum hr γ.1 γ.2)
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_range fun T => ∑ V ∈ Finset.range (2^J),
            shared r (height J r γ.1 γ.2) (height J r T V)]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.sum_range fun V => shared r (height J r γ.1 γ.2) (height J r T V)]
        have b : (∑ δ : Γ, ((common (l γ) (l δ)).card : ℝ)) ≤
            2^J * r + 2^J * (2^J * (4*J)) := by exact_mod_cast a
        refine b.trans_eq ?_
        rw [gc]
        field_simp) (by
        rw [k]
        linarith only [s])
    have co := compare cL cA h hb.le T
    -- the mean of the staircases is as close to the line as the worst staircase
    have cρ := R.cont
    set D := √(2*Fintype.card N) * (√(lack R P r (2^J)) +
      2 * ∑ j ∈ Finset.Ico 1 J, √(lack R P (2^(j+1)) (2^j))) with hD
    have di : root P (straight R r - average R p l) ≤ D := by
      let g (γ : Γ) (x : Cell → G) : ℝ := p γ * ‖R.ρ (hol (l γ) x) - straight R r x‖
      have cg (γ : Γ) : Continuous (g γ) :=
        continuous_const.mul (((cρ.comp (hol_cont _)).sub (cρ.comp (hol_cont _))).norm)
      have a := root_le (P := P) Finset.univ (cL.cont.sub cA.cont) cg fun x => by
        have e : (straight R r - average R p l) x =
            ∑ γ, p γ • (straight R r x - R.ρ (hol (l γ) x)) := by
          simp only [Pi.sub_apply,WilsonPathStep.average,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,ps,
            one_smul]
        rw [e]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p γ by positivity),norm_sub_rev]
      refine a.trans ?_
      have b (γ : Γ) : √(∫ x, g γ x^2 ∂P) ≤ p γ * D := by
        have q : ∫ x, g γ x^2 ∂P = p γ^2 *
            ∫ x, ‖R.ρ (hol (l γ) x) - straight R r x‖^2 ∂P := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_pow _ _ _)
        rw [q,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
        exact mul_le_mul_of_nonneg_left (stair_root h hb.le hr γ.1 γ.2) (by positivity)
      refine (Finset.sum_le_sum fun γ _ => b γ).trans_eq ?_
      rw [← Finset.sum_mul,ps,one_mul]
    rw [straight_drift h,Real.sqrt_mul (by positivity)] at co
    have c0 : 0 < √(2*Fintype.card N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    refine le_of_mul_le_mul_left (co.trans ?_) c0
    rw [mul_add,add_comm]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left di (Real.sqrt_nonneg _)).trans_eq ?_
      rw [hD]
      ring
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have q := mul_le_mul_of_nonneg_left (st.trans (mul_le_mul_of_nonneg_left o n0.le))
      (Nat.cast_nonneg T : (0:ℝ) ≤ T)
    refine q.trans ?_
    rw [k]
    have m : (0:ℝ) ≤ Fintype.card N * (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * T) := by
      positivity
    have j : (0:ℝ) ≤ J := Nat.cast_nonneg J
    have f : (r:ℝ)/2^J + 4*J ≤ 2 + 6*J + r/2^J := by linarith only [j]
    have w := mul_le_mul_of_nonneg_left f m
    linarith only [w]

end

end
end Theory.WilsonTension
