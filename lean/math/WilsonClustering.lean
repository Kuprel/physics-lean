import math.WilsonFiniteGap

/-!
# Volume-independent clustering for small Wilson coupling parameter β

On the periodic four-dimensional lattice, `clustering` bounds a connected
correlation of two bounded continuous observables. The bound depends on
the size of the second support and the time separation in lattice units.
There is no volume factor. The proof resamples one link at a time. Each
resampling sees at most six plaquettes and transfers a controlled fraction
of that link's oscillation to the neighbouring links.

The explicit range 0 ≤ β ≤ 1/1152 is sufficient. No optimality is asserted.
The final theorem compares both finite-lattice estimates with the running
of the bare coefficient in the Wilson construction.
-/
namespace Theory.WilsonLocal
open Filter Topology MeasureTheory Real Finset WilsonTransfer
noncomputable section

/-! ## Single-link oscillations -/

section
variable {I G : Type} [DecidableEq I]

/-- Configurations which can differ only at link i. -/
def Apart (i : I) (x y : I → G) := ∀ j, j ≠ i → x j = y j

/-- Link-by-link oscillation estimates. -/
def Osc (f : (I → G) → ℝ) (a : I → ℝ) :=
  ∀ i x y, Apart i x y → |f x - f y| ≤ a i

def replace (i : I) (x z : I → G) := Function.update x i (z i)

omit [DecidableEq I] in
theorem Osc.pos [Nonempty G] {f : (I → G) → ℝ} {a : I → ℝ} (h : Osc f a) (i : I) :
    0 ≤ a i := by
  let x : I → G := fun _ => Classical.arbitrary G
  simpa using h i x x (fun _ _ => rfl)

theorem replace_same (i : I) (x z w : I → G) :
    Apart i (replace i x z) (replace i x w) := by
  intro j hj
  simp [replace,hj]

theorem replace_self (i : I) (x z : I → G) : Apart i x (replace i x z) := by
  intro j hj
  simp [replace,hj]

theorem replace_apart (i j : I) {x y : I → G} (h : Apart j x y) (z : I → G) :
    Apart j (replace i x z) (replace i y z) := by
  intro k hk
  by_cases e : k = i
  · simp [replace,e]
  simp [replace,e,h k hk]

theorem replace_eq {i : I} {x y : I → G} (h : Apart i x y) (z : I → G) :
    replace i x z = replace i y z := by
  funext j
  by_cases e : j = i
  · simp [replace,e]
  simp [replace,e,h j e]

theorem Osc.all [Fintype I] {f : (I → G) → ℝ} {a : I → ℝ}
    (h : Osc f a) (x y : I → G) : |f x - f y| ≤ ∑ i, a i := by
  suffices b : ∀ s : Finset I, ∀ z, (∀ i ∉ s, x i = z i) → |f x - f z| ≤ ∑ i ∈ s, a i from
    b univ y (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    have e : x = z := funext fun i => hz i (by simp)
    simp [e]
  | @insert i s hi ih =>
    intro z hz
    let w := replace i z x
    have q : ∀ j ∉ s, x j = w j := by
      intro j hj
      by_cases e : j = i
      · simp [w,replace,e]
      simpa [w,replace,e] using hz j (by simp [hj,e])
    rw [sum_insert hi,add_comm]
    refine (abs_sub_le _ (f w) _).trans (add_le_add (ih w q) ?_)
    rw [abs_sub_comm]
    exact h i _ _ (replace_self i z x)

def moved (n : I → Finset I) (i : I) (a : I → ℝ) (j : I) :=
  a j - (if j = i then a j else 0) + (if j ∈ n i then a i / 96 else 0)

theorem weight_drop [Fintype I] {n : I → Finset I} {a w : I → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hw : ∀ j, 0 ≤ w j)
    (size : ∀ i, (n i).card ≤ 24) (near : ∀ i, ∀ j ∈ n i, w j ≤ 2 * w i) (i : I) :
    ∑ j, moved n i a j * w j ≤ (∑ j, a j * w j) - a i * w i / 2 := by
  have l : (∑ j ∈ n i, w j) ≤ (24 : ℝ) * (2 * w i) := by
    have v := sum_le_card_nsmul (n i) w (2 * w i) (near i)
    rw [nsmul_eq_mul] at v
    exact v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size i)
      (mul_nonneg (by norm_num) (hw i)))
  simp only [moved,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left l (ha i)]

end

/-! ## Iteration of the local bounds -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [Nonempty I] [Nonempty G] [TopologicalSpace G]

/-- Iterate the single-link estimates. The iteration speed depends on the
number of links. The limiting covariance estimate does not. -/
theorem decay {n : I → Finset I} {w : I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (size : ∀ i, (n i).card ≤ 24)
    (near : ∀ i, ∀ j ∈ n i, w j ≤ 2 * w i)
    (L : C(I → G,ℝ) → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (const : ∀ c, L (ContinuousMap.const _ c) = 0)
    (lip : ∀ f g : C(I → G,ℝ), ∀ B : ℝ, (∀ x, |f x - g x| ≤ B) → |L f - L g| ≤ M * B)
    (move : ∀ (f : C(I → G,ℝ)) a, Osc f a → ∀ i,
      ∃ g : C(I → G,ℝ), Osc g (moved n i a) ∧ (∀ x, |f x - g x| ≤ a i) ∧
        (w i < 1 → L f = L g))
    {f : C(I → G,ℝ)} {a : I → ℝ} (hf : Osc f a) :
    |L f| ≤ 2*M * ∑ i, a i * w i := by
  let N := (Fintype.card I : ℝ)
  have hN : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have p : 0 < N := zero_lt_one.trans_le hN
  let q := 1 - 1/(2*N)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hN]))
  have sq : q < 1 := sub_lt_self _ (by positivity)
  have aux (k : ℕ) (F : C(I → G,ℝ)) (b : I → ℝ) (h : Osc F b) :
      |L F| ≤ 2*M * (∑ i, b i * w i) + M * q^k * ∑ i, b i := by
    induction k generalizing F b with
    | zero =>
      let x : I → G := fun _ => Classical.arbitrary G
      have r := lip F (ContinuousMap.const _ (F x)) (∑ i, b i) (fun y => h.all y x)
      rw [const,sub_zero] at r
      rw [pow_zero,mul_one]
      exact r.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (sum_nonneg fun i _ => mul_nonneg (h.pos i) (hw i))))
    | succ k ih =>
      obtain ⟨i,_,hi⟩ := univ.exists_max_image b univ_nonempty
      obtain ⟨g,eg,mg,far⟩ := move F b h i
      have err : |L F - L g| ≤ M * (b i * w i) := by
        rcases lt_or_ge (w i) 1 with t|t
        · rw [far t,sub_self,abs_zero]
          exact mul_nonneg hm (mul_nonneg (h.pos i) (hw i))
        exact (lip F g _ mg).trans
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (h.pos i) t) hm)
      have dw := weight_drop h.pos hw size near i
      have su : (∑ j, moved n i b j) ≤ q * ∑ j, b j := by
        have a := weight_drop h.pos (w := fun _ => 1) (fun _ => zero_le_one) size
          (fun _ _ _ => by norm_num) i
        simp only [mul_one] at a
        have mx : ∑ j, b j ≤ N * b i := by
          simpa [nsmul_eq_mul,N] using sum_le_card_nsmul univ b (b i) hi
        refine a.trans ?_
        dsimp only [q]
        rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
        exact sub_le_sub_left ((div_le_iff₀ (by positivity)).mpr (by linarith only [mx])) _
      have d := mul_le_mul_of_nonneg_left dw (show 0 ≤ 2*M by positivity)
      have v := mul_le_mul_of_nonneg_left su (show 0 ≤ M * q^k by positivity)
      have e : |L F| ≤ |L F - L g| + |L g| := by
        simpa only [sub_add_cancel] using abs_add_le (L F - L g) (L g)
      rw [pow_succ]
      linarith only [e,err,d,v,ih g _ eg]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one hq sq
  have z := (((t.const_mul M).mul_const (∑ i, a i)).const_add (2*M * ∑ i, a i * w i))
  simpa using ge_of_tendsto z (Eventually.of_forall fun k => aux k f a hf)

end

/-! ## Normalized averages -/

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (T : Step X)

/-- Normalize each row at the current boundary condition. -/
def avg (x : X) (f : C(X,ℝ)) := T.act f x / T.act 1 x

theorem avg_const (x : X) (r : ℝ) : avg T x (ContinuousMap.const X r) = r := by
  have e : ContinuousMap.const X r = r • (1 : C(X,ℝ)) := by ext y; simp
  have p := T.act_pos (g := 1) (fun _ => one_pos) x
  rw [avg,e,T.rescale,mul_div_cancel_right₀ _ p.ne']

theorem avg_close (x : X) (f g : C(X,ℝ)) (B : ℝ)
    (h : ∀ z, |f z - g z| ≤ B) : |avg T x f - avg T x g| ≤ B := by
  have p := T.act_pos (g := 1) (fun _ => one_pos) x
  rw [avg,avg,← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p]
  change |(∫ z, T.K x z * f z ∂T.μ) - ∫ z, T.K x z * g z ∂T.μ| ≤
    B * (∫ z, T.K x z * (1 : C(X,ℝ)) z ∂T.μ)
  rw [← integral_sub (T.integrable x f) (T.integrable x g),← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <|
    integral_mono ((T.integrable x f).sub (T.integrable x g)).norm
      ((T.integrable x 1).const_mul B) (fun z => ?_)
  change ‖T.K x z * f z - T.K x z * g z‖ ≤ B * (T.K x z * 1)
  have a := T.pos.le.trans (T.range x z).1
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg a,mul_one,mul_comm B]
  exact mul_le_mul_of_nonneg_left (h z) a

theorem avg_range (x y : X) (f : C(X,ℝ)) (A : ℝ) (h : ∀ u v, |f u - f v| ≤ A) :
    |avg T x f - avg T y f| ≤ (1 - T.δ) * A := by
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn ⟨x,Set.mem_univ _⟩ f.continuous.continuousOn
  have l (u) : f v * (1 : C(X,ℝ)) u ≤ f u := by
    rw [ContinuousMap.one_apply,mul_one]
    exact hv (Set.mem_univ u)
  have r (u) : f u ≤ (A + f v) * (1 : C(X,ℝ)) u := by
    rw [ContinuousMap.one_apply,mul_one,← sub_le_iff_le_add]
    exact (le_abs_self _).trans (h u v)
  have a := T.ratio (g := 1) (fun _ => one_pos) l r 1 x y
  rw [pow_one,add_sub_cancel_right] at a
  exact a

end

/-! ## Resampling estimates -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [Fintype I] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem replace_cont (i : I) :
    Continuous (fun p : (I → G) × (I → G) => replace i p.1 p.2) :=
  continuous_fst.update i ((continuous_apply i).comp continuous_snd)

def vary (i : I) (f : C(I → G,ℝ)) (x : I → G) : C(I → G,ℝ) :=
  ⟨fun z => f (replace i x z),f.continuous.comp
    (continuous_const.update i (continuous_apply i))⟩

variable (T : Step (I → G)) (i : I)

/-- Conditional expectation over the single link i. -/
def resample (f : C(I → G,ℝ)) : C(I → G,ℝ) :=
  ⟨fun x => avg T x (vary i f x),by
    let F (x z : I → G) := T.K x z * f (replace i x z)
    have a : Continuous F.uncurry := T.cont.mul (f.continuous.comp (replace_cont i))
    exact (average_cont T.μ (f := F) a).div (T.act 1).continuous
      (fun x => (T.act_pos (g := 1) (fun _ => one_pos) x).ne')⟩

theorem shift_bound {f : C(I → G,ℝ)} {a : I → ℝ} (hf : Osc f a) (x : I → G) :
    |f x - resample T i f x| ≤ a i := by
  rw [← avg_const T x (f x)]
  exact avg_close T x _ (vary i f x) _ (fun z => hf i _ _ (replace_self i x z))

omit [DecidableEq I] in
theorem avg_eq {x y : I → G} (e : ∀ z, T.K x z = T.K y z) (f : C(I → G,ℝ)) :
    avg T x f = avg T y f := by simp only [avg,Step.act,ContinuousMap.coe_mk,e]

theorem fixed {x y : I → G} (e : ∀ z, T.K x z = T.K y z)
    (f : C(I → G,ℝ)) (h : Apart i x y) :
    resample T i f x = resample T i f y := by
  change avg T x (vary i f x) = avg T y (vary i f y)
  rw [avg_eq T e]
  congr 1
  ext z
  exact congrArg f (replace_eq h z)

theorem resample_osc [Nonempty G] {f : C(I → G,ℝ)} {a : I → ℝ} (hf : Osc f a)
    (hd : T.δ = 95/96) {n : I → Finset I}
    (own : ∀ x y, Apart i x y → ∀ z, T.K x z = T.K y z)
    (outside : ∀ j ∉ n i, ∀ x y, Apart j x y → ∀ z, T.K x z = T.K y z) :
    Osc (resample T i f) (moved n i a) := by
  intro j x y h
  by_cases e : j = i
  · subst j
    rw [fixed T i (own x y h) f h,sub_self,abs_zero,moved,if_pos rfl,sub_self,zero_add]
    split
    · exact div_nonneg (hf.pos i) (by norm_num)
    exact le_rfl
  have b : |avg T x (vary i f x) - avg T x (vary i f y)| ≤ a j :=
    avg_close T x _ _ _ (fun z => hf j _ _ (replace_apart i j h z))
  change |avg T x (vary i f x) - avg T y (vary i f y)| ≤ _
  rw [moved,if_neg e,sub_zero]
  refine (abs_sub_le _ (avg T x (vary i f y)) _).trans (add_le_add b ?_)
  split
  · have q := avg_range T x y (vary i f y) (a i) (fun z w => hf i _ _ (replace_same i y z w))
    rw [hd] at q
    linarith only [q]
  next hj =>
    rw [avg_eq T (outside j hj x y h),sub_self,abs_zero]

end

/-! ## The Haar prior -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable [Group G] [IsTopologicalGroup G] (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

omit [T2Space G] in
/-- Resampling one coordinate from an independent Haar field leaves the prior unchanged. -/
theorem refresh (i : I) {f : (I → G) → ℝ} (hf : Continuous f) :
    (∫ x, ∫ z, f (replace i x z) ∂μ ∂μ) = ∫ x, f x ∂μ := by
  let H (x z : I → G) := f (replace i x (z*x))
  have h : Continuous H.uncurry := hf.comp (continuous_fst.update i
    ((continuous_apply i).comp (continuous_snd.mul continuous_fst)))
  have e (x) : (∫ z, H x z ∂μ) = ∫ z, f (replace i x z) ∂μ :=
    integral_mul_right_eq_self (μ := μ) (fun z => f (replace i x z)) x
  have j (z x : I → G) : H x z = f ((Pi.mulSingle i (z i) : I → G) * x) := by
    unfold H
    congr 1
    ext u
    by_cases a : u = i
    · simp [replace,a]
    simp [replace,a]
  simp_rw [← e]
  rw [integral_integral_swap_of_hasCompactSupport (f := H) h (HasCompactSupport.of_compactSpace _)]
  simp only [j,integral_mul_left_eq_self,integral_const,probReal_univ,one_smul]

end

/-! ## Local plaquette energies -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {P : Type} [Fintype P]

/-- Each plaquette depends on at most four links and each link belongs to
at most six plaquettes. The energy includes the bare action coefficient. -/
structure Action (I G P : Type) [DecidableEq I] [TopologicalSpace G] [Fintype P] where
  links : P → Finset I
  four : ∀ p, (links p).card ≤ 4
  six : ∀ i, (univ.filter (fun p => i ∈ links p)).card ≤ 6
  energy : P → C(I → G,ℝ)
  localize : ∀ p x y, (∀ i ∈ links p, x i = y i) → energy p x = energy p y
  small : ∀ p x, 0 ≤ energy p x ∧ energy p x ≤ 1/576

namespace Action
variable (A : Action I G P)

def touch (i : I) := univ.filter (fun p => i ∈ A.links p)
def near (i : I) := (A.touch i).biUnion A.links

def weight (s : Finset P) (x : I → G) := exp (-(∑ p ∈ s, A.energy p x))

omit [Fintype I] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem size (i : I) : (A.near i).card ≤ 24 := by
  refine card_biUnion_le.trans ?_
  have b := sum_le_card_nsmul (A.touch i) (fun p => (A.links p).card) 4 (fun p _ => A.four p)
  rw [smul_eq_mul] at b
  exact b.trans (Nat.mul_le_mul_right 4 (A.six i))

omit [Fintype I] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem cont (s : Finset P) : Continuous (A.weight s) := by
  exact (continuous_finsetSum s (fun p _ => (A.energy p).continuous)).neg.rexp

omit [Fintype I] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem bounds (i : I) (x : I → G) :
    95/96 ≤ A.weight (A.touch i) x ∧ A.weight (A.touch i) x ≤ 1 := by
  have u : (∑ p ∈ A.touch i, A.energy p x) ≤ 1/96 := by
    have b := sum_le_card_nsmul (A.touch i) (fun p => A.energy p x) (1/576)
      (fun p _ => (A.small p x).2)
    rw [nsmul_eq_mul] at b
    have l : ((A.touch i).card : ℝ) ≤ 6 := by exact_mod_cast (show (A.touch i).card ≤ 6 from A.six i)
    linarith only [b,l]
  unfold weight
  constructor
  · exact le_trans (by linarith only [u]) (one_sub_le_exp_neg _)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun p _ => (A.small p x).1))

omit [Fintype I] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem factor (i : I) (x z : I → G) :
    A.weight univ (replace i x z) =
      A.weight (univ.filter fun p => i ∉ A.links p) x * A.weight (A.touch i) (replace i x z) := by
  unfold weight touch
  rw [← exp_add,← neg_add,add_comm]
  congr 2
  rw [← sum_filter_add_sum_filter_not univ (fun p => i ∈ A.links p)
    (fun p => A.energy p (replace i x z))]
  congr 1
  refine sum_congr rfl fun p hp => A.localize p _ _ (fun j hj => ?_)
  exact (replace_self i x z j (by rintro rfl; exact (mem_filter.mp hp).2 hj)).symm

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

def step (i : I) : Step (I → G) where
  μ := μ
  prob := inferInstance
  K x z := A.weight (A.touch i) (replace i x z)
  cont := (A.cont (A.touch i)).comp (replace_cont i)
  δ := 95/96
  pos := by norm_num
  le := by norm_num
  range x z := A.bounds i (replace i x z)

end Action

end

/-! ## The Gibbs identity -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {P : Type} [Fintype P]

namespace Action
variable (A : Action I G P)

variable [Group G] [IsTopologicalGroup G] (μ : Measure (I → G)) [IsProbabilityMeasure μ]

omit [Group G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [CompactSpace G] [SecondCountableTopology G] [Fintype I] in
theorem same (i : I) (x y : I → G) (h : Apart i x y) (z : I → G) :
    (A.step μ i).K x z = (A.step μ i).K y z := by
  simp only [step,replace_eq h]

omit [Group G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [CompactSpace G] [SecondCountableTopology G] [Fintype I] in
theorem outside (i j : I) (hj : j ∉ A.near i) (x y : I → G) (h : Apart j x y) (z : I → G) :
    (A.step μ i).K x z = (A.step μ i).K y z := by
  simp only [step,weight]
  congr 2
  refine sum_congr rfl (fun p hp => A.localize p _ _ (fun k hk => ?_))
  exact replace_apart i j h z k (by rintro rfl; exact hj (mem_biUnion.mpr ⟨p,hp,hk⟩))

/-- Unnormalized integral of a product under the Gibbs density. -/
def pair (F f : C(I → G,ℝ)) :=
  ∫ x, A.weight univ x * F x * f x ∂μ

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem conditional (i : I) (F f : C(I → G,ℝ))
    (hf : ∀ x y, Apart i x y → F x = F y) :
    A.pair μ F f = A.pair μ F (resample (A.step μ i) i f) := by
  let T := A.step μ i
  let g := resample T i f
  have c (u : C(I → G,ℝ)) : Continuous (fun x => A.weight univ x * F x * u x) :=
    ((A.cont _).mul F.continuous).mul u.continuous
  unfold pair
  rw [← refresh μ i (c f),← refresh μ i (c g)]
  apply integral_congr_ae
  filter_upwards with x
  have e (z) : F (replace i x z) = F x := (hf x _ (replace_self i x z)).symm
  have r (z) : g (replace i x z) = g x :=
    (fixed T i (A.same μ i x _ (replace_self i x z)) f (replace_self i x z)).symm
  let B := A.weight (univ.filter fun p => i ∉ A.links p) x * F x
  have d (z : I → G) : A.weight univ (replace i x z) * F (replace i x z) =
      B * T.K x z := by
    rw [A.factor i,e,mul_right_comm]
    rfl
  change (∫ z, A.weight univ (replace i x z) * F (replace i x z) * f (replace i x z) ∂μ) =
    ∫ z, A.weight univ (replace i x z) * F (replace i x z) * g (replace i x z) ∂μ
  simp only [d,r,mul_assoc,integral_const_mul,integral_mul_const]
  have a : T.act 1 x = ∫ z, T.K x z ∂μ := by
    simp only [Step.act,ContinuousMap.coe_mk,ContinuousMap.one_apply,mul_one]
    rfl
  have b := T.act_pos (g := 1) (fun _ => one_pos) x
  rw [← a]
  change B * T.act (vary i f x) x = B * (T.act 1 x * (T.act (vary i f x) x / T.act 1 x))
  rw [mul_div_cancel₀ _ b.ne']

end Action

end

/-! ## A weighted correlation estimate -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {P : Type} [Fintype P]

namespace Action
variable (A : Action I G P)

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

def Z := ∫ x, A.weight univ x ∂μ

omit [T2Space G] in
theorem mass : 0 < A.Z μ := by
  have h (x : I → G) : 0 < A.weight univ x := exp_pos _
  refine (integral_pos_iff_support_of_nonneg (fun x => (h x).le)
    ((A.cont univ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
  have e : Function.support (A.weight univ) = Set.univ := Set.eq_univ_of_forall fun x => (h x).ne'
  rw [e,measure_univ]
  exact one_pos

omit [T2Space G] in
theorem lip (F : C(I → G,ℝ)) {M : ℝ} (hm : 0 ≤ M) (hF : ∀ x, |F x| ≤ M)
    (f g : C(I → G,ℝ)) (B : ℝ) (h : ∀ x, |f x - g x| ≤ B) :
    |A.pair μ F f - A.pair μ F g| ≤ M * A.Z μ * B := by
  have i (u : C(I → G,ℝ)) : Integrable (fun x => A.weight univ x * F x * u x) μ :=
    (((A.cont univ).mul F.continuous).mul u.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have j := (A.cont univ).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  unfold pair Z
  rw [← integral_sub (i f) (i g),← integral_const_mul,← integral_mul_const,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ((i f).sub (i g)).norm
    ((j.const_mul M).mul_const B) (fun x => ?_))
  have u : 0 ≤ A.weight univ x := (exp_pos _).le
  simp only [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg u]
  rw [mul_comm M]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF x) u) (h x) (abs_nonneg _) (mul_nonneg u hm)

variable [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [Nonempty I]

theorem weighted {w : I → ℝ} (hw : ∀ j, 0 ≤ w j)
    (nearby : ∀ i, ∀ j ∈ A.near i, w j ≤ 2 * w i)
    (F f : C(I → G,ℝ)) {M : ℝ} (hm : 0 ≤ M) (hF : ∀ x, |F x| ≤ M)
    (center : A.pair μ F 1 = 0) (support : ∀ i, w i < 1 → ∀ x y, Apart i x y → F x = F y)
    {a : I → ℝ} (hf : Osc f a) :
    |A.pair μ F f| ≤ 2 * (M * A.Z μ) * ∑ i, a i * w i := by
  refine decay hw A.size nearby (A.pair μ F) (mul_nonneg hm (A.mass μ).le) ?_
    (A.lip μ F hm hF) ?_ hf
  · intro c
    simpa only [pair,ContinuousMap.one_apply,ContinuousMap.const_apply,mul_one,
      integral_mul_const,zero_mul] using congrArg (fun x => x * c) center
  intro u b hb i
  let T := A.step μ i
  exact ⟨resample T i u, resample_osc T i hb rfl (A.same μ i) (A.outside μ i),
    shift_bound T i hb,fun hi => A.conditional μ i F u (support i hi)⟩

end Action

end

/-! ## Centering -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {P : Type} [Fintype P]

namespace Action
variable (A : Action I G P)

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

def expect (f : C(I → G,ℝ)) := (∫ x, A.weight univ x * f x ∂μ) / A.Z μ

def centered (F : C(I → G,ℝ)) := F - ContinuousMap.const _ (A.expect μ F)

omit [T2Space G] in
theorem expected (F : C(I → G,ℝ)) {M : ℝ} (hm : 0 ≤ M) (hF : ∀ x, |F x| ≤ M) :
    |A.expect μ F| ≤ M := by
  have b := A.lip μ F hm hF 1 0 1 (by intro; simp)
  rw [expect,abs_div,abs_of_pos (A.mass μ),div_le_iff₀ (A.mass μ)]
  simpa only [pair,ContinuousMap.one_apply,ContinuousMap.zero_apply,mul_one,mul_zero,
    integral_zero,sub_zero] using b

omit [T2Space G] in
theorem covariance (F f : C(I → G,ℝ)) :
    A.pair μ (A.centered μ F) f / A.Z μ =
      A.expect μ (F*f) - A.expect μ F * A.expect μ f := by
  let m := A.expect μ F
  have e (x) : A.weight univ x * A.centered μ F x * f x =
      A.weight univ x * (F*f) x - m * (A.weight univ x * f x) := by
    change A.weight univ x * (F x - m) * f x = A.weight univ x * (F x * f x) - _
    ring
  have i (g : C(I → G,ℝ)) : Integrable (fun x => A.weight univ x * g x) μ :=
    ((A.cont univ).mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [pair,e]
  rw [integral_sub (i _) ((i f).const_mul m),integral_const_mul,sub_div,mul_div_assoc]
  rfl

omit [T2Space G] in
theorem centered_zero (F : C(I → G,ℝ)) : A.pair μ (A.centered μ F) 1 = 0 := by
  have e : A.expect μ 1 = 1 := by
    simp only [expect,ContinuousMap.one_apply,mul_one]
    exact div_self (A.mass μ).ne'
  have h := A.covariance μ F 1
  rw [mul_one,e,mul_one,sub_self,div_eq_iff (A.mass μ).ne',zero_mul] at h
  exact h

end Action

end

/-! ## Distance weights -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {P : Type} [Fintype P]

namespace Action
variable (A : Action I G P)

variable [Group G] [IsTopologicalGroup G] (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [Nonempty I]

/-- d can be any integer layer label changing by at most one on a plaquette.
The estimate has no factor depending on the size of the enclosing lattice. -/
theorem cluster (d : I → ℕ)
    (slow : ∀ p i, i ∈ A.links p → ∀ j ∈ A.links p, d i ≤ d j + 1)
    (F f : C(I → G,ℝ)) {M B : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ M) (hf : ∀ x, |f x| ≤ B)
    (left : ∀ i, d i ≠ 0 → ∀ x y, Apart i x y → F x = F y)
    (s : Finset I) (right : ∀ i ∉ s, ∀ x y, Apart i x y → f x = f y)
    (r : ℕ) (far : ∀ i ∈ s, r ≤ d i) :
    |A.expect μ (F*f) - A.expect μ F * A.expect μ f| ≤
      8 * M * B * s.card * (1/2 : ℝ)^r := by
  let w (i : I) := (1/2 : ℝ)^(d i)
  let a (i : I) := if i ∈ s then 2 * B else 0
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have e (i) (j) (h : j ∈ A.near i) : w j ≤ 2 * w i := by
    obtain ⟨p,hp,hj⟩ := mem_biUnion.mp h
    have l := slow p i (mem_filter.mp hp).2 j hj
    have q : (1/2 : ℝ)^(d j + 1) ≤ (1/2 : ℝ)^d i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) l
    rw [pow_succ] at q
    unfold w
    linarith only [q]
  have u : Osc f a := by
    intro i x y h
    unfold a
    split
    · exact (abs_sub _ _).trans ((add_le_add (hf x) (hf y)).trans_eq (two_mul B).symm)
    next hi => rw [right i hi x y h,sub_self,abs_zero]
  have c (x) : |A.centered μ F x| ≤ 2*M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hF x) (A.expected μ F hm hF))
  have v (i) (hi : w i < 1) (x y) (h : Apart i x y) : A.centered μ F x = A.centered μ F y := by
    have p : d i ≠ 0 := by intro p; simp [w,p] at hi
    simp only [centered,ContinuousMap.sub_apply,ContinuousMap.const_apply,left i p x y h]
  have a₀ := A.weighted μ hw e (A.centered μ F) f (show 0 ≤ 2 * M by positivity) c (A.centered_zero μ F) v u
  have k : ∑ i, a i * w i ≤ (s.card : ℝ) * (2 * B * (1/2 : ℝ)^r) := by
    simp only [a,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (far i hi)) (by positivity)
  rw [← A.covariance μ F f,abs_div,abs_of_pos (A.mass μ),div_le_iff₀ (A.mass μ)]
  have hz := A.mass μ
  refine a₀.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq ?_)
  ring

end Action

end

/-! ## The Wilson action -/

section
variable {I G : Type} [DecidableEq I]
variable {P : Type}

/-- The four oriented sides are listed in the same order as in the Wilson action.
Opposite sides of the plaquette are traversed in opposite directions. -/
structure Sides (I P : Type) where
  a : P → I
  b : P → I
  c : P → I
  d : P → I

namespace Sides
variable (S : Sides I P)

def links (p : P) : Finset I := {S.a p,S.b p,S.c p,S.d p}

theorem four (p : P) : (S.links p).card ≤ 4 := by
  have e := card_insert_le (S.a p) ({S.b p,S.c p,S.d p} : Finset I)
  have f := card_insert_le (S.b p) ({S.c p,S.d p} : Finset I)
  have g := card_insert_le (S.c p) ({S.d p} : Finset I)
  unfold links
  rw [card_singleton] at g
  omega

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Type} [Fintype N]
  [DecidableEq N] [Nonempty N] (R : Colour G N) [Fintype P]

def face (p : P) (x : I → G) := x (S.a p) * (x (S.b p) * ((x (S.c p))⁻¹ * (x (S.d p))⁻¹))

def wilson (six : ∀ i, (univ.filter (fun p => i ∈ S.links p)).card ≤ 6)
    {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152) : Action I G P where
  links := S.links
  four := S.four
  six := six
  energy p := ⟨fun x => β * (1 - R.trace (S.face p x)),by
    have c : Continuous (S.face (G := G) p) := by unfold face; fun_prop
    exact continuous_const.mul (continuous_const.sub (R.cont_trace.comp c))⟩
  localize p x y h := by
    have e : S.face p x = S.face p y := by
      unfold face
      rw [h (S.a p) (by simp [links]),h (S.b p) (by simp [links]),
        h (S.c p) (by simp [links]),h (S.d p) (by simp [links])]
    simp only [ContinuousMap.coe_mk,e]
  small p x := by
    obtain ⟨l,u⟩ := abs_le.mp (R.bound (S.face p x))
    change 0 ≤ β * (1 - R.trace (S.face p x)) ∧ β * (1 - R.trace (S.face p x)) ≤ 1/576
    exact ⟨mul_nonneg hb (sub_nonneg.mpr u), by linarith only [mul_le_mul_of_nonneg_left l hb,hs]⟩

def density (β : ℝ) (x : I → G) := exp (-β * ∑ p, (1 - R.trace (S.face p x)))

variable (six : ∀ i, (univ.filter (fun p => i ∈ S.links p)).card ≤ 6)
  {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)

theorem weight (x : I → G) :
    (S.wilson R six hb hs).weight univ x = S.density R β x := by
  simp only [Action.weight,wilson,ContinuousMap.coe_mk,density,neg_mul,mul_sum,sum_neg_distrib]

end Sides

end

/-! ## Wilson moments -/

section
variable {I G : Type} [DecidableEq I]
variable [Fintype I] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable [Group G] [IsTopologicalGroup G] {P N : Type} [Fintype N] [DecidableEq N]
  [Fintype P]

namespace Sides
variable (S : Sides I P) (R : Colour G N) (μ : Measure (I → G))
  [IsProbabilityMeasure μ] [Nonempty N]

def moment (β : ℝ) (f : C(I → G,ℝ)) :=
  (∫ x, S.density R β x * f x ∂μ) / (∫ x, S.density R β x ∂μ)

variable (six : ∀ i, (univ.filter (fun p => i ∈ S.links p)).card ≤ 6)
  {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)

include six hb hs in
omit [T2Space G] in
theorem partition_pos : 0 < ∫ x, S.density R β x ∂μ := by
  simpa only [Action.Z,S.weight R six hb hs] using (S.wilson R six hb hs).mass μ

variable [Nonempty I] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

include six hb hs in
/-- Exponential clustering in the small-β Wilson theory. The support
size is the number of links used by the second observable. There is
no dependence on the number of plaquettes or the size of the box. -/
theorem wilson_cluster (d : I → ℕ)
    (slow : ∀ p i, i ∈ S.links p → ∀ j ∈ S.links p, d i ≤ d j + 1)
    (F f : C(I → G,ℝ)) {M B : ℝ} (hm : 0 ≤ M) (hb' : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ M) (hf : ∀ x, |f x| ≤ B)
    (left : ∀ i, d i ≠ 0 → ∀ x y, Apart i x y → F x = F y)
    (s : Finset I) (right : ∀ i ∉ s, ∀ x y, Apart i x y → f x = f y)
    (r : ℕ) (far : ∀ i ∈ s, r ≤ d i) :
    |S.moment R μ β (F*f) - S.moment R μ β F * S.moment R μ β f| ≤
      8 * M * B * s.card * (1/2 : ℝ)^r := by
  simpa only [moment,Action.expect,Action.Z,S.weight R six hb hs] using
    (S.wilson R six hb hs).cluster μ d slow F f hm hb' hF hf left s right r far

end Sides

end

/-! ## The lattice

The dimension is D + 3. The number D is an instance argument. Its default value is 1, so all
statements without the variable `[Extra]` are about four dimensions. -/

/-- The number of dimensions beyond three. -/
class Extra where
  /-- the number of additional directions -/
  D : ℕ

/-- Four dimensions, the default. -/
instance four : Extra := ⟨1⟩

/-- At least four dimensions. -/
class Deep extends Extra where
  /-- there is a direction besides 0, 1 and 2 -/
  pos : 0 < D

section
variable [Extra]

abbrev Axis := Fin (Extra.D + 3)
abbrev Plane := {p : Axis × Axis // p.1 < p.2}

/-- The first directions are different. -/
theorem axis_ne {i j : ℕ} (hi : i < Extra.D+3) (hj : j < Extra.D+3) (h : i ≠ j) :
    (Fin.ofNat (Extra.D+3) i : Axis) ≠ Fin.ofNat (Extra.D+3) j := by
  intro e
  have q := congrArg Fin.val e
  simp only [Fin.ofNat] at q
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at q
  exact h q

theorem axis10 : (1 : Axis) ≠ 0 := axis_ne (i := 1) (j := 0) (by omega) (by omega) (by omega)
theorem axis20 : (2 : Axis) ≠ 0 := axis_ne (i := 2) (j := 0) (by omega) (by omega) (by omega)
theorem axis21 : (2 : Axis) ≠ 1 := axis_ne (i := 2) (j := 1) (by omega) (by omega) (by omega)

/-- The planes which contain a direction. -/
def touching (i : Axis) := univ.filter (fun p : Plane => p.val.1 = i ∨ p.val.2 = i)

/-- Forward links on a periodic lattice. For a torus of side L take
V = (Axis → ZMod L) and let u be the coordinate unit vectors. -/
def grid {V : Type} [AddCommGroup V] (u : Axis → V) : Sides (V × Axis) (V × Plane) where
  a p := (p.1,p.2.val.1)
  b p := (p.1 + u p.2.val.1,p.2.val.2)
  c p := (p.1 + u p.2.val.2,p.2.val.1)
  d p := (p.1,p.2.val.2)

end

section
variable [h : Deep]

theorem axis30 : (3 : Axis) ≠ 0 :=
  axis_ne (i := 3) (j := 0) (by have := h.pos; omega) (by omega) (by omega)
theorem axis31 : (3 : Axis) ≠ 1 :=
  axis_ne (i := 3) (j := 1) (by have := h.pos; omega) (by omega) (by omega)
theorem axis32 : (3 : Axis) ≠ 2 :=
  axis_ne (i := 3) (j := 2) (by have := h.pos; omega) (by omega) (by omega)

end

/-! ## Four-dimensional incidence -/

section
theorem three : ∀ i, (touching i).card = 3 := by decide

variable {V : Type} [AddCommGroup V] (u : Axis → V)

variable [DecidableEq V] [Fintype V]

theorem six (e : V × Axis) :
    (univ.filter fun p => e ∈ (grid u).links p).card ≤ 6 := by
  obtain ⟨x,i⟩ := e
  let A (p : Plane) := (x,p)
  let B (p : Plane) := (x - u (if p.val.1 = i then p.val.2 else p.val.1),p)
  have h : (univ.filter fun p => (x,i) ∈ (grid u).links p) ⊆
      (touching i).image A ∪ (touching i).image B := by
    rintro ⟨y,p⟩ h
    have a := (mem_filter.mp h).2
    simp only [Sides.links,grid,mem_insert,mem_singleton,Prod.mk.injEq] at a
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨p,by simp [touching],rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,by simp [touching],
        by simp [B,p.property.ne]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,by simp [touching],by simp [B]⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨p,by simp [touching],rfl⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by rw [three])))

end

/-! ## Periodic time separation -/

section
variable [Extra]

abbrev Site (L : ℕ) := Axis → ZMod L
abbrev Link (L : ℕ) := Site L × Axis

variable {L : ℕ} [NeZero L]

def side (L : ℕ) (i : Axis) : Site L := Pi.single i 1

def circle (t : ZMod L) := min t.val (L - t.val)

def layer (e : Link L) := circle (e.1 0)

omit [Extra] in
theorem circle_step (t : ZMod L) :
    circle (t+1) ≤ circle t + 1 ∧ circle t ≤ circle (t+1) + 1 := by
  have e : (1 : ZMod L).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h := ZMod.val_lt t
  unfold circle
  rcases lt_or_ge (t.val + (1 : ZMod L).val) L with b|b
  · rw [ZMod.val_add_of_lt b]
    omega
  rw [ZMod.val_add_of_le b]
  omega

theorem layer_slow (p : Site L × Plane) (i : Link L) (hi : i ∈ (grid (side L)).links p)
    (j : Link L) (hj : j ∈ (grid (side L)).links p) : layer i ≤ layer j + 1 := by
  have a (k : Axis) : (p.1 + side L k) 0 = p.1 0 ∨ (p.1 + side L k) 0 = p.1 0 + 1 := by
    by_cases h : 0 = k
    · right; simp [side,← h]
    left; simp [side,h]
  have b (e : Link L) (h : e ∈ (grid (side L)).links p) :
      layer e = circle (p.1 0) ∨ layer e = circle (p.1 0 + 1) := by
    have r : e.1 0 = p.1 0 ∨ e.1 0 = p.1 0 + 1 := by
      simp only [Sides.links,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact a _
      · exact a _
      · exact Or.inl rfl
    exact r.imp (congrArg circle) (congrArg circle)
  have w := circle_step (p.1 0)
  have x := b i hi
  have y := b j hj
  omega

variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N]

/-- Wilson moments on the periodic lattice with side length L. -/
def wilson (R : Colour G N) (μ : Measure (Link L → G)) (β : ℝ) (f : C(Link L → G,ℝ)) :=
  (grid (side L)).moment R μ β f

end

section
variable {L : ℕ} [NeZero L] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N]

/-- Uniform decay in temporal separation measured in lattice steps, in the
strong-coupling regime. The Haar measure can be continuous. -/
theorem time_cluster (R : Colour G N) (μ : Measure (Link L → G))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)
    (F f : C(Link L → G,ℝ)) {M B : ℝ} (hm : 0 ≤ M) (hB : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ M) (hf : ∀ x, |f x| ≤ B)
    (left : ∀ i, layer i ≠ 0 → ∀ x y, Apart i x y → F x = F y)
    (s : Finset (Link L)) (right : ∀ i ∉ s, ∀ x y, Apart i x y → f x = f y)
    (r : ℕ) (far : ∀ i ∈ s, r ≤ layer i) :
    |wilson R μ β (F*f) - wilson R μ β F * wilson R μ β f| ≤
      8 * M * B * s.card * (1/2 : ℝ)^r :=
  (grid (side L)).wilson_cluster R μ (six _) hb hs layer layer_slow F f hm hB hF hf left s right r far

end

/-! ## Integration against the Wilson law -/

section
variable {L : ℕ} [NeZero L] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

omit [SecondCountableTopology G] [T2Space G] in
theorem haar_right : ν.IsMulRightInvariant := by
  constructor
  intro g
  have : IsProbabilityMeasure (ν.map (· * g)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Product Haar prior, tilted by the normalized Wilson density. -/
def law [Extra] (L : ℕ) [NeZero L] (β : ℝ) : Measure (Link L → G) :=
  let μ := Measure.pi (fun _ : Link L => ν)
  let D := (grid (side L)).density R β
  μ.withDensity (fun x => ENNReal.ofReal (D x / ∫ y, D y ∂μ))

omit [T2Space G] [ν.IsHaarMeasure] in
theorem integral_law {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152) (f : C(Link L → G,ℝ)) :
    (∫ x, f x ∂law R ν L β) = wilson R (Measure.pi (fun _ => ν)) β f := by
  let S := grid (side L)
  let μ := Measure.pi (fun _ : Link L => ν)
  let D := S.density R β
  let Z := ∫ y, D y ∂μ
  have p : 0 < Z := S.partition_pos R μ (six _) hb hs
  have c : Continuous D := by
    have h := (S.wilson R (six _) hb hs).cont univ
    exact h.congr (S.weight R (six _) hb hs)
  have m : Measurable (fun x => ENNReal.ofReal (D x / Z)) :=
    (c.div_const Z).measurable.ennreal_ofReal
  have a (x) : 0 ≤ D x / Z := div_nonneg (exp_pos _).le p.le
  change (∫ x, f x ∂(μ.withDensity (fun x => ENNReal.ofReal (D x / Z)))) =
    (∫ x, D x * f x ∂μ) / Z
  rw [integral_withDensity_eq_integral_toReal_smul m
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (a _),smul_eq_mul,div_mul_eq_mul_div,integral_div]

theorem clustering {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)
    (F f : C(Link L → G,ℝ)) {M B : ℝ} (hm : 0 ≤ M) (hB : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ M) (hf : ∀ x, |f x| ≤ B)
    (left : ∀ i, layer i ≠ 0 → ∀ x y, Apart i x y → F x = F y)
    (s : Finset (Link L)) (right : ∀ i ∉ s, ∀ x y, Apart i x y → f x = f y)
    (r : ℕ) (far : ∀ i ∈ s, r ≤ layer i) :
    |(∫ x, F x * f x ∂law R ν L β) -
      (∫ x, F x ∂law R ν L β) * (∫ x, f x ∂law R ν L β)| ≤
      8 * M * B * s.card * (1/2 : ℝ)^r := by
  let μ := Measure.pi (fun _ : Link L => ν)
  have : μ.IsMulRightInvariant := haar_right μ
  change |(∫ x, (F*f) x ∂law R ν L β) - _| ≤ _
  rw [integral_law R ν hb hs,integral_law R ν hb hs,integral_law R ν hb hs]
  exact time_cluster R μ hb hs F f hm hB hF hf left s right r far

end

/-! ## Normalization at every coupling -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G) [IsProbabilityMeasure ν]

theorem probability [Extra] (L : ℕ) [NeZero L] (β : ℝ) :
    IsProbabilityMeasure (law R ν L β) := by
  let S := grid (side L)
  let μ := Measure.pi (fun _ : Link L => ν)
  let D := S.density R β
  let Z := ∫ y, D y ∂μ
  have c : Continuous D := by
    unfold D Sides.density
    apply Continuous.rexp
    apply continuous_const.mul
    apply continuous_finsetSum
    intro p _
    have e : Continuous (S.face (G := G) p) := by unfold Sides.face; fun_prop
    exact continuous_const.sub (R.cont_trace.comp e)
  have i : Integrable D μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have p : 0 < Z := integral_exp_pos (μ := μ)
    (f := fun x => -β * ∑ t, (1 - R.trace (S.face t x))) i
  have q : Integrable (fun x => D x / Z) μ :=
    (c.div_const Z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a : (0 : (Link L → G) → ℝ) ≤ᵐ[μ] (fun x => D x / Z) :=
    Eventually.of_forall fun x => div_nonneg (exp_pos _).le p.le
  have w : (∫ x, D x / Z ∂μ) = 1 := by rw [integral_div]; exact div_self p.ne'
  constructor
  change μ.withDensity (fun x => ENNReal.ofReal (D x / Z)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal q a,w,ENNReal.ofReal_one]

end

/-! ## Continuum scaling -/

section
/-- Running of the bare coefficient in the existence theorem. The mesh
is the reciprocal of d, and p is the volume index. -/
def Running (d : ℕ → ℕ) (β : ℕ → ℕ → ℝ) :=
  ∃ slope : ℝ, 0 < slope ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ p, |β n p / log (d n : ℝ) - slope| < ε

theorem Running.grows {d : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
    (h : Running d β) (hd : StrictMono d) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ p, B < β n p := by
  obtain ⟨b,hb,k⟩ := h
  have t : Tendsto (fun n => log (d n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop)
  have p : 0 < b/2 := by positivity
  filter_upwards [k _ p,t.eventually (eventually_gt_atTop 0),
    t.eventually (eventually_gt_atTop (B/(b/2)))] with n hn he ha
  intro v
  have u : b/2 < β n v / log (d n : ℝ) := by
    linarith only [(abs_lt.mp (hn v)).1]
  exact ((div_lt_iff₀' p).mp ha).trans ((lt_div_iff₀ he).mp u)

/-- On the running family, the global slice estimate degenerates even at
fixed physical volume. The local estimate above also leaves its proven
coupling range. The conclusion holds along every volume selection. -/
theorem Running.limit {d : ℕ → ℕ} {β : ℕ → ℕ → ℝ} (h : Running d β)
    (hd : StrictMono d) (period p : ℕ → ℕ) (hp : ∀ k, 1 ≤ period k) :
    (∀ᶠ n : ℕ in atTop, ∀ k, 1/1152 < β n k) ∧
    Tendsto (fun n => -(d n : ℝ) *
      log (1 - exp (-2 * β n (p n) * (3 * (period (p n) * d n)^3 : ℕ)))) atTop (𝓝 0) := by
  refine ⟨h.grows hd _,whole_slice_limit d (fun n => 3 * (period (p n) * d n)^3)
    (fun n => β n (p n)) hd ?_⟩
  filter_upwards [h.grows hd 1] with n b
  have i : d n ≤ 3 * (period (p n) * d n)^3 := by
    have j := Nat.le_mul_of_pos_left (d n) (hp (p n))
    exact j.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  exact (show (d n : ℝ) ≤ ((3 * (period (p n) * d n)^3 : ℕ) : ℝ) by exact_mod_cast i).trans
    (le_mul_of_one_le_left (by positivity) (b _).le)

end
end
end Theory.WilsonLocal
