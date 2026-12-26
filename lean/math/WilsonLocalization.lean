import Mathlib
import math.Irreducible

/-!
# Four-dimensional localization and low-energy spectral weight

The conclusion of `local_weight` for a pair of spectral measures is a bound
by 15552 (R u)² times their total mass. R scales both the three spatial
axes and the time average. The constant is independent of R and u.

The time average uses the positive-frequency sine integral as in the
Wilson construction (YM/EveryPhase/Average.lean). Here a finite spatial
grid replaces spatial Fourier inversion. A large low-energy signal on the
grid would violate the diagonal bound forced by locality. The estimate
does not by itself exclude arbitrarily small positive energies.
-/

set_option autoImplicit false

namespace Theory.WilsonLocalization
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

section
variable {ι : Type} [Fintype ι]

/-- Squared modulus of the sum of the phase factors. -/
def gain (a : ι → ℝ) : ℝ := ∑ i, ∑ j, Real.cos (a i - a j)

theorem gain_nonneg (a : ι → ℝ) : 0 ≤ gain a := by
  have eq : gain a = (∑ i, Real.cos (a i))^2 + (∑ i, Real.sin (a i))^2 := by
    simp only [gain, Real.cos_sub, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
  rw [eq]
  positivity

theorem gain_large {a : ι → ℝ} (ha : ∀ i j, |a i - a j| ≤ 1) :
    (Fintype.card ι : ℝ)^2 / 2 ≤ gain a := by
  calc
    _ = ∑ _ : ι, ∑ _ : ι, (1/2 : ℝ) := by simp; ring
    _ ≤ gain a := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      have b := sq_le_sq.mpr (by simpa using ha i j : |a i - a j| ≤ |(1:ℝ)|)
      linarith only [b, Real.one_sub_sq_div_two_le_cos (x := a i - a j)]

theorem sine_sum (a : ι → ℝ) (z : ℝ) :
    (∑ i, ∑ j, Real.sin (z + (a i - a j))) = Real.sin z * gain a := by
  simp only [gain, Real.sin_add, Real.sin_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end

/-- The time average has one sign on the entire positive-energy half-line. -/
def response (z : ℝ) : ℝ := ∫ s in Ioc (0 : ℝ) 1, Real.sin (z*s)

theorem response_nonneg {z : ℝ} (h : 0 ≤ z) : 0 ≤ response z := by
  rcases h.eq_or_lt with e | p
  · simp [response, ← e]
  rw [response, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.sin p.ne', integral_sin]
  simp only [mul_zero, mul_one, Real.cos_zero, smul_eq_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))

theorem response_lower {z : ℝ} (h : z ∈ Icc (0:ℝ) 1) : z / 4 ≤ response z := by
  rw [response, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    z / 4 = ∫ s in (0:ℝ)..1, (z/2)*s := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((show Continuous (fun s : ℝ => (z/2)*s) by fun_prop).intervalIntegrable ..)
        ((show Continuous (fun s => Real.sin (z*s)) by fun_prop).intervalIntegrable ..) ?_
      intro s hs
      have p := mul_nonneg h.1 hs.1
      have b := mul_le_one₀ h.2 hs.1 hs.2
      have l : 1/2 ≤ 2 / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        linarith only [Real.pi_lt_four]
      refine le_trans ?_ (Real.mul_le_sin p (by linarith only [b, Real.pi_gt_three]))
      linarith only [mul_le_mul_of_nonneg_right l p]

section
variable {X ι : Type} [MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsFiniteMeasure μ]
  {e : X → ℝ} {a : X → ι → ℝ}

/-- One grid of spatial translates. The off-diagonal terms vanish by locality. -/
def Cancellation (μ : Measure X) (e : X → ℝ) (a : X → ι → ℝ) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) 1, ∀ i j, i ≠ j →
    (∫ p, Real.sin (e p * s + (a p i - a p j)) ∂μ) = 0

theorem int_sin (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun p => Real.sin (f p)) μ :=
  Integrable.of_bound hf.sin.aestronglyMeasurable 1 (ae_of_all μ fun _ => Real.abs_sin_le_one _)

theorem diag_bound (he : Measurable e) (ha : ∀ i, Measurable (fun p => a p i))
    (hc : Cancellation μ e a) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    (∫ p, Real.sin (e p * s) * gain (a p) ∂μ) ≤ Fintype.card ι * μ.real univ := by
  have hi (i j : ι) : Integrable (fun p => Real.sin (e p * s + (a p i - a p j))) μ :=
    int_sin μ ((he.mul_const s).add ((ha i).sub (ha j)))
  have hsum (i : ι) : Integrable (fun p => ∑ j, Real.sin (e p * s + (a p i - a p j))) μ :=
    integrable_finsetSum _ (fun j _ => hi i j)
  simp_rw [← sine_sum]
  rw [integral_finsetSum _ (fun i _ => hsum i)]
  calc
    _ ≤ ∑ _ : ι, μ.real univ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hi i j),
        Finset.sum_eq_single i (fun j _ h => hc s hs i j h.symm) (by simp)]
      simpa using (integral_mono (hi i i) (integrable_const (1:ℝ)) (fun p => Real.sin_le_one _))
    _ = _ := by simp

theorem response_bound (he : Measurable e) (ha : ∀ i, Measurable (fun p => a p i))
    (hc : Cancellation μ e a) :
    Integrable (fun p => response (e p) * gain (a p)) μ ∧
    (∫ p, response (e p) * gain (a p) ∂μ) ≤ Fintype.card ι * μ.real univ := by
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  let f (p : X) (s : ℝ) := Real.sin (e p * s) * gain (a p)
  have hi : Integrable (Function.uncurry f) (μ.prod τ) := by
    change Integrable (fun q : X × ℝ => Real.sin (e q.1 * q.2) * gain (a q.1)) (μ.prod τ)
    simp_rw [← sine_sum]
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
    exact int_sin _ (((he.comp measurable_fst).mul measurable_snd).add
      (((ha i).comp measurable_fst).sub ((ha j).comp measurable_fst)))
  have eq (p : X) : response (e p) * gain (a p) = ∫ s, f p s ∂τ :=
    (integral_mul_const _ _).symm
  simp_rw [eq]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  have b : ∀ᵐ s ∂τ, (∫ p, f p s ∂μ) ≤ Fintype.card ι * μ.real univ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => diag_bound he ha hc hs
  simpa [τ] using integral_mono_ae hi.integral_prod_right (integrable_const _) b

end

section
variable {X ι : Type} [MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsFiniteMeasure μ]
  {e : X → ℝ} {a : X → ι → ℝ}

/-- The spatial gain grows quadratically in the number of grid points.
The integral after off-diagonal cancellation grows only linearly. -/
theorem shell (he : Measurable e) (ha : ∀ i, Measurable (fun p => a p i))
    (hc : Cancellation μ e a) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    (hp : ∀ᵐ p ∂μ, 0 ≤ e p) (hs : ∀ᵐ p ∂μ, e p ≤ u → ∀ i j, |a p i - a p j| ≤ 1) :
    μ.real (e ⁻¹' Ioc (u/2) u) * (u * (Fintype.card ι : ℝ)^2 / 16) ≤
      Fintype.card ι * μ.real univ := by
  obtain ⟨hi,hb⟩ := response_bound he ha hc
  let S := e ⁻¹' Ioc (u/2) u
  let c := u * (Fintype.card ι : ℝ)^2 / 16
  have hm : MeasurableSet S := he measurableSet_Ioc
  calc
    _ = ∫ _ in S, c ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ p in S, response (e p) * gain (a p) ∂μ := by
      apply integral_mono_ae (integrable_const _) hi.integrableOn
      filter_upwards [ae_restrict_of_ae hp, ae_restrict_of_ae hs, ae_restrict_mem hm] with p h l m
      have b : e p ∈ Ioc (u/2) u := m
      have z : u/8 ≤ response (e p) := by
        linarith only [b.1, response_lower (z := e p) ⟨h,b.2.trans hu.2⟩]
      have pu := hu.1
      exact le_trans (le_of_eq (show c = u/8 * ((Fintype.card ι : ℝ)^2 / 2) by unfold c; ring))
        (mul_le_mul z (gain_large (l b.2)) (by positivity) (response_nonneg h))
    _ ≤ _ := le_trans (setIntegral_le_integral hi
      (hp.mono fun p h => mul_nonneg (response_nonneg h) (gain_nonneg _))) hb

end

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {e : X → ℝ}

/-- Sum the shell inequalities, taking the limit on the punctured interval
so that a vacuum atom never contributes. -/
theorem below (he : Measurable e) {A : ℝ} (ha : 0 ≤ A)
    (b : ∀ u ∈ Ioc (0:ℝ) 1, μ.real (e ⁻¹' Ioc (u/2) u) ≤ A * u^2)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    μ.real (e ⁻¹' Ioc 0 u) ≤ 4/3 * A * u^2 := by
  let r (n : ℕ) := u * (1/2:ℝ)^n
  let S (n : ℕ) := e ⁻¹' Ioc 0 (r n)
  have h0 := hu.1
  have hr (n) : r n ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold r; positivity, mul_le_one₀ hu.2 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have rs (n : ℕ) : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
  have anti : Antitone S := by
    refine antitone_nat_of_succ_le fun n p hp => ⟨hp.1,hp.2.trans ?_⟩
    rw [rs]
    linarith only [(hr n).1]
  have step (n : ℕ) :
      μ.real (S n) ≤ μ.real (S (n+1)) + 4/3 * A * ((r n)^2 - (r (n+1))^2) := by
    let B := e ⁻¹' Ioc (r (n+1)) (r n)
    have ht : S n = S (n+1) ∪ B := by
      ext p
      simp only [S,B,mem_preimage,mem_Ioc,mem_union,rs]
      constructor
      · intro h
        exact (le_or_gt (e p) (r n/2)).imp (fun l => ⟨h.1,l⟩) (fun l => ⟨l,h.2⟩)
      rintro (h|h) <;> constructor <;> linarith only [h.1,h.2,(hr n).1]
    have hd : Disjoint (S (n+1)) B := disjoint_left.mpr (fun _ h l => l.1.not_ge h.2)
    rw [ht, measureReal_union hd (he measurableSet_Ioc)]
    apply add_le_add_right
    unfold B
    rw [rs]
    exact (b _ (hr n)).trans_eq (by ring)
  have est (n : ℕ) : μ.real (S 0) ≤ μ.real (S n) + 4/3 * A * (u^2 - (r n)^2) := by
    induction n with
    | zero => simp [r]
    | succ n ih => linarith only [ih,step n]
  have lim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul u
  have emp : (⋂ n, S n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p h => ?_
    have l : ∀ n, e p ∈ Ioc 0 (r n) := fun n => (mem_iInter.mp h n : p ∈ S n)
    exact (l 0).1.not_ge (ge_of_tendsto lim (Eventually.of_forall fun n => (l n).2))
  have t := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (he measurableSet_Ioc).nullMeasurableSet) anti ⟨0,by finiteness⟩
  rw [emp,measure_empty] at t
  have z : Tendsto (fun n => μ.real (S n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp t
  have d : μ.real (S 0) ≤ 0 + 4/3 * A * u^2 := by
    refine ge_of_tendsto (z.add tendsto_const_nhds) (Eventually.of_forall fun n => (est n).trans ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))
  simpa [S,r] using d

end

/-- A spatial cube with n sites per axis. -/
abbrev Grid (n : ℕ) := Fin 3 → Fin n

def phase {X : Type} {n : ℕ} (k : X → Fin 3 → ℝ) (p : X) (i : Grid n) : ℝ :=
  ∑ d, (i d).val * k p d

theorem phase_spread {X : Type} {n : ℕ} {k : X → Fin 3 → ℝ} {p : X}
    {u : ℝ} (hu : 0 < u) (hn : (n:ℝ) ≤ 1/(9*u) + 1) (hk : ∀ d, |k p d| ≤ 3*u)
    (i j : Grid n) : |phase k p i - phase k p j| ≤ 1 := by
  rw [phase, phase, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, (1/3:ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      have h (x : Fin n) : (x.val:ℝ) + 1 ≤ n := by exact_mod_cast x.isLt
      have b : |((i d).val:ℝ) - (j d).val| ≤ 1 / (9*u) := by
        rw [abs_le]
        constructor <;> linarith only [h (i d), h (j d), hn,
          Nat.cast_nonneg (α := ℝ) (i d).val, Nat.cast_nonneg (α := ℝ) (j d).val]
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul b (hk d) (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
    _ = _ := by norm_num

theorem grid_size {u : ℝ} (hu : 0 < u) (n : ℕ) (hn : 1/(9*u) < (n:ℝ)) :
    1 ≤ 729 * u^3 * Fintype.card (Grid n) := by
  have h := pow_le_pow_left₀ (by norm_num) ((div_lt_iff₀ (by positivity : 0 < 9*u)).mp hn).le 3
  simp only [Grid, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  linarith only [h]

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {e : X → ℝ} {k : X → Fin 3 → ℝ}

/-- Three spatial axes give a quadratic bound. The scaled energy is the
energy times the duration used in the time average. -/
theorem grid_bound (he : Measurable e) (hk : ∀ d, Measurable (fun p => k p d))
    (hp : ∀ᵐ p ∂μ, 0 ≤ e p) (hcone : ∀ᵐ p ∂μ, ∀ d, |k p d| ≤ 3*e p)
    (hc : ∀ n : ℕ, Cancellation μ e (phase (n := n) k)) {u : ℝ} (hu : 0 < u) :
    μ.real (e ⁻¹' Ioc 0 u) ≤ 15552 * μ.real univ * u^2 := by
  have pos : 0 ≤ μ.real univ := measureReal_nonneg
  by_cases h : u ≤ 1
  · suffices a : ∀ v ∈ Ioc (0:ℝ) 1, μ.real (e ⁻¹' Ioc (v/2) v) ≤ 11664 * μ.real univ * v^2 by
      exact (below he (by positivity) a ⟨hu,h⟩).trans_eq (by ring)
    intro v hv
    have p := hv.1
    let n := ⌊1/(9*v)⌋₊ + 1
    have small : (n:ℝ) ≤ 1/(9*v) + 1 := by
      unfold n
      push_cast
      exact add_le_add (Nat.floor_le (by positivity)) le_rfl
    have large : 1/(9*v) < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one (1/(9*v))
    have hm (i : Grid n) : Measurable fun p => phase k p i :=
      Finset.measurable_fun_sum _ (fun d _ => (hk d).const_mul _)
    have ha : ∀ᵐ q ∂μ, e q ≤ v → ∀ i j : Grid n, |phase k q i - phase k q j| ≤ 1 :=
      hcone.mono fun q hq w => phase_spread p small (fun d => (hq d).trans (by gcongr))
    have hs := shell he hm (hc n) hv hp ha
    let N : ℝ := Fintype.card (Grid n)
    have size : 1 ≤ 729*v^3*N := grid_size p n large
    have np : 0 < N := pos_of_mul_pos_right (zero_lt_one.trans_le size) (by positivity)
    let w := μ.real (e ⁻¹' Ioc (v/2) v)
    have aux : w * (v*N) ≤ 16 * μ.real univ := by
      apply le_of_mul_le_mul_right _ np
      change w * (v*N^2/16) ≤ N * μ.real univ at hs
      linarith only [hs]
    calc
      w ≤ w * (729*v^3*N) := le_mul_of_one_le_right measureReal_nonneg size
      _ = 729 * v^2 * (w * (v*N)) := by ring
      _ ≤ 729 * v^2 * (16 * μ.real univ) := by gcongr
      _ = _ := by ring
  have q : 1 ≤ u^2 := one_le_pow₀ (le_of_not_ge h)
  exact (measureReal_mono (subset_univ _)).trans
    ((show μ.real univ ≤ 15552 * μ.real univ by linarith only [pos]).trans
      (le_mul_of_one_le_right (by positivity) q))

end

abbrev Event := EuclideanSpace ℝ (Fin 4)

def shift {n : ℕ} (R s : ℝ) (i j : Grid n) : Event :=
  WithLp.toLp 2 (Fin.lastCases (R*s) (fun d => ((i d).val - ((j d).val : ℝ)) * (3*R)))

theorem shift_time {n : ℕ} (R s : ℝ) (i j : Grid n) :
    shift R s i j (Fin.last 3) = R*s := by simp only [shift, WithLp.ofLp_toLp, Fin.lastCases_last]

theorem shift_space {n : ℕ} (R s : ℝ) (i j : Grid n) (d : Fin 3) :
    shift R s i j d.castSucc = ((i d).val - ((j d).val : ℝ)) * (3*R) := by simp [shift]

theorem shift_far {n : ℕ} {R : ℝ} (hr : 0 < R) (s : ℝ) {i j : Grid n} (h : i ≠ j) :
    ∃ d : Fin 3, 3*R ≤ |shift R s i j d.castSucc| := by
  obtain ⟨d,hd⟩ := Function.ne_iff.mp h
  refine ⟨d,?_⟩
  rw [shift_space, abs_mul, abs_of_pos (by positivity : 0 < 3*R)]
  apply le_mul_of_one_le_left (by positivity)
  rw [le_abs]
  rcases lt_or_gt_of_ne hd with lt | gt
  · right
    have t : ((i d).val : ℝ) + 1 ≤ (j d).val := by exact_mod_cast lt
    linarith
  · left
    have t : ((j d).val : ℝ) + 1 ≤ (i d).val := by exact_mod_cast gt
    linarith

theorem shift_inner {n : ℕ} (R s : ℝ) (i j : Grid n) (p : Event) :
    ⟪p,shift R s i j⟫_ℝ = R * p (Fin.last 3) * s +
      (phase (fun q : Event => fun d : Fin 3 => 3*R*q d.castSucc) p i -
       phase (fun q : Event => fun d : Fin 3 => 3*R*q d.castSucc) p j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp only [Pi.star_apply, star_trivial, shift_time, shift_space, phase, ← Finset.sum_sub_distrib]
  rw [add_comm]
  congr 1
  · ring
  exact Finset.sum_congr rfl (fun d _ => by ring)

theorem sine_transform (μ : Measure Event) [IsFiniteMeasure μ] (x : Event) :
    (∫ p, Real.sin ⟪p,x⟫_ℝ ∂μ) = (charFun μ x).im := by
  have h : Integrable (fun p => Complex.exp ((⟪p,x⟫_ℝ : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  simpa only [RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im, charFun] using integral_im h

section
variable {μ ν : Measure Event} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Forward spectral support and a vanishing commutator on the indicated
spatial translates suffice. No bound depends on the choice of field. -/
theorem local_weight {R : ℝ} (hr : 0 < R)
    (hc : ∀ᵐ p ∂(μ + ν), ∀ d : Fin 3, |p d.castSucc| ≤ p (Fin.last 3))
    (loc : ∀ x : Event, |x (Fin.last 3)| ≤ R → (∃ d : Fin 3, 3*R ≤ |x d.castSucc|) →
      charFun μ x = charFun ν (-x))
    {u : ℝ} (hu : 0 < u) :
    (μ + ν).real ((fun p : Event => p (Fin.last 3)) ⁻¹' Ioc 0 u) ≤
      15552 * (μ.real univ + ν.real univ) * (R*u)^2 := by
  let e := fun p : Event => R * p (Fin.last 3)
  let k := fun p : Event => fun d : Fin 3 => 3*R*p d.castSucc
  have he : Measurable e := by unfold e; fun_prop
  have hk (d : Fin 3) : Measurable (fun p => k p d) := by unfold k; fun_prop
  have hp : ∀ᵐ p ∂(μ+ν), 0 ≤ e p :=
    hc.mono fun p h => mul_nonneg hr.le ((abs_nonneg _).trans (h 0))
  have ha : ∀ᵐ p ∂(μ+ν), ∀ d, |k p d| ≤ 3 * e p := by
    filter_upwards [hc] with p h d
    unfold k e
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3*R), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (h d) (by positivity)
  have cancel (n : ℕ) : Cancellation (μ+ν) e (phase (n := n) k) := by
    intro s hs i j h
    let x := shift R s i j
    have ht : |x (Fin.last 3)| ≤ R := by
      have p := hs.1
      rw [show x (Fin.last 3) = R*s from shift_time .., abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right hr.le hs.2
    have eq := loc x ht (shift_far hr s h)
    have hi (m : Measure Event) [IsFiniteMeasure m] :
        Integrable (fun p => Real.sin ⟪p,x⟫_ℝ) m := int_sin _ (by fun_prop)
    have q (p) : e p*s + (phase k p i - phase k p j) = ⟪p,x⟫_ℝ := (shift_inner ..).symm
    simp_rw [q]
    rw [integral_add_measure (hi μ) (hi ν), sine_transform, sine_transform, eq,
      charFun_neg, Complex.conj_im, neg_add_cancel]
  have g := grid_bound he hk hp ha cancel (mul_pos hr hu)
  have eq : e ⁻¹' Ioc 0 (R*u) = (fun p : Event => p (Fin.last 3)) ⁻¹' Ioc 0 u := by
    ext p
    simp only [mem_preimage, mem_Ioc, e, mul_pos_iff_of_pos_left hr, mul_le_mul_iff_right₀ hr]
  rw [eq, measureReal_add_apply (s := univ)] at g
  exact g

end

end
end Theory.WilsonLocalization
