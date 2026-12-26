import math.EuclideanWordStrings
import math.ThermalEta

/-!
# The string limit is a chiral charge and two free chiral bosons

Row 7l proved that Migdal's partition function of U(N) gauge theory on a torus converges, as
`N → ∞` with `t = λ · area`, to

  `θ(t) · P(e^{-t/2})²`,

where `θ(t) = ∑ₘ e^{-t m²/2}` is the U(1) flux sum and `P(x) = ∑_δ x^{|δ|}` is the sum over Young
diagrams.

This file proves Euler's product `P(x) = ∏_{k ≥ 1} (1 - x^k)⁻¹` for `0 ≤ x < 1`. A Young diagram is
a finite multiset of column heights, so the diagrams are the states of one chiral boson with a mode
of every positive frequency `k`, occupied `δ_k` times. The limit is therefore

  `θ(t) / φ(t/2)²`,  where `φ(b) = ∏_{k ≥ 1} (1 - e^{-b k})`,

that is, a compact chiral charge and two free chiral bosons, one for each orientation of the
strings. With Dedekind's `η` of `ThermalEta` it is `θ(t) e^{-t/24} / η(i t/(4π))²`.

The modular transformations of `θ` (row 7i's flux–instanton duality) and of `η` exchange small and
large area. The dual form

  `√(t/(8π)) e^{2π²/(3t) - t/24} · (∑ₙ e^{-2π²n²/t}) / φ(8π²/t)²`

shows that as `t → 0` the limit behaves like `√(t/(8π)) e^{2π²/(3t)}`. This is Cardy's growth for
central charge two: two chiral bosons at inverse temperature `t/2` have free energy
`2 · π²/(6 · t/2) = 2π²/(3t)`.

Migdal's formula remains an input, as in row 7l.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-! ## Euler's product -/

theorem size_zero : size 0 = 0 := Finsupp.sum_zero_index

theorem size_add (δ₁ δ₂ : Diagram) : size (δ₁ + δ₂) = size δ₁ + size δ₂ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem size_single (a n : ℕ) : size (Finsupp.single a n) = n * (a + 1) :=
  Finsupp.sum_single_index (zero_mul _)

theorem diagram_erase_add (δ : Diagram) (a : ℕ) : δ.erase a + Finsupp.single a (δ a) = δ := by
  ext j
  by_cases h : j = a
  · subst h
    simp
  · simp [Finsupp.erase_ne h, Ne.symm h]

/-- The weight `x^{|δ|}`, kept only on the diagrams whose column heights `j + 1` have `j ∈ s`. -/
def trunc (x : ℝ) (s : Finset ℕ) (δ : Diagram) : ℝ := if δ.support ⊆ s then x ^ size δ else 0

theorem trunc_nonneg {x : ℝ} (h0 : 0 ≤ x) (s : Finset ℕ) (δ : Diagram) : 0 ≤ trunc x s δ := by
  unfold trunc
  split_ifs
  · exact pow_nonneg h0 _
  · exact le_rfl

theorem trunc_support {x : ℝ} {s : Finset ℕ} {δ : Diagram} (h : trunc x s δ ≠ 0) :
    δ.support ⊆ s := by
  by_contra hc
  exact h (ite_eq_right hc)

/-- Euler's product for finitely many column heights. -/
theorem trunc_hasSum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) :
    HasSum (trunc x s) (∏ k ∈ s, (1 - x ^ (k + 1))⁻¹) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : trunc x ∅ = fun δ => if δ = 0 then 1 else 0 := by
      funext δ
      by_cases h : δ = 0
      · subst h
        simp [trunc, size_zero]
      · simp [trunc, h]
    rw [e, Finset.prod_empty]
    exact hasSum_ite_eq 0 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hr0 : 0 ≤ x ^ (a + 1) := pow_nonneg h0 _
    have hr1 : x ^ (a + 1) < 1 := pow_lt_one₀ h0 h1 (Nat.succ_ne_zero a)
    have hg := hasSum_geometric_of_lt_one hr0 hr1
    have hp := hg.mul ih (hg.summable.mul_of_nonneg ih.summable (fun n => pow_nonneg hr0 n)
      (trunc_nonneg h0 s))
    refine (hasSum_iff_hasSum_of_ne_zero_bij
      (g := fun p : ℕ × Diagram => (x ^ (a + 1)) ^ p.1 * trunc x s p.2)
      (fun p => p.1.2 + Finsupp.single a p.1.1) ?_ ?_ ?_).mpr hp
    · rintro ⟨⟨n₁, δ₁⟩, h₁⟩ ⟨⟨n₂, δ₂⟩, h₂⟩ h
      have s₁ : δ₁.support ⊆ s :=
        trunc_support (right_ne_zero_of_mul (Function.mem_support.mp h₁))
      have s₂ : δ₂.support ⊆ s :=
        trunc_support (right_ne_zero_of_mul (Function.mem_support.mp h₂))
      have z₁ : δ₁ a = 0 := Finsupp.notMem_support_iff.mp fun h' => ha (s₁ h')
      have z₂ : δ₂ a = 0 := Finsupp.notMem_support_iff.mp fun h' => ha (s₂ h')
      have h' : δ₁ + Finsupp.single a n₁ = δ₂ + Finsupp.single a n₂ := h
      have hn : n₁ = n₂ := by
        have := congrArg (fun δ : Diagram => δ a) h'
        simpa [z₁, z₂] using this
      subst hn
      have hd : δ₁ = δ₂ := add_right_cancel h'
      subst hd
      rfl
    · intro δ hδ
      have hs := trunc_support (Function.mem_support.mp hδ)
      have hes : (δ.erase a).support ⊆ s := by
        intro j hj
        rw [Finsupp.support_erase, Finset.mem_erase] at hj
        exact (Finset.mem_insert.mp (hs hj.2)).resolve_left hj.1
      have hval : (x ^ (a + 1)) ^ (δ a) * trunc x s (δ.erase a) = trunc x (insert a s) δ := by
        rw [trunc, trunc, ite_eq_left hes, ite_eq_left hs]
        conv_rhs => rw [← diagram_erase_add δ a]
        rw [size_add, size_single, pow_add x (size (δ.erase a)) (δ a * (a + 1)),
          mul_comm (δ a) (a + 1), pow_mul x (a + 1) (δ a)]
        ring
      have hne : (x ^ (a + 1)) ^ (δ a) * trunc x s (δ.erase a) ≠ 0 := by
        rw [hval]
        exact Function.mem_support.mp hδ
      exact ⟨⟨(δ a, δ.erase a), Function.mem_support.mpr hne⟩, diagram_erase_add δ a⟩
    · rintro ⟨⟨n, δ'⟩, hq⟩
      have hs' : δ'.support ⊆ s :=
        trunc_support (right_ne_zero_of_mul (Function.mem_support.mp hq))
      have hsub : (δ' + Finsupp.single a n).support ⊆ insert a s := by
        intro j hj
        rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
        · exact Finset.mem_insert_of_mem (hs' h)
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
          exact Finset.mem_insert_self a s
      show trunc x (insert a s) (δ' + Finsupp.single a n) = (x ^ (a + 1)) ^ n * trunc x s δ'
      rw [trunc, trunc, ite_eq_left hsub, ite_eq_left hs', size_add, size_single,
        pow_add x (size δ') (n * (a + 1)), mul_comm n (a + 1), pow_mul x (a + 1) n]
      ring

/-- **Euler's product.** For `0 ≤ x < 1` the Young diagrams, weighted by `x` per box, sum to
`∏_{k ≥ 1} (1 - x^k)⁻¹`. -/
theorem euler_diagrams {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasProd (fun k : ℕ => (1 - x ^ (k + 1))⁻¹) (∑' δ : Diagram, x ^ size δ) := by
  have key : Tendsto (fun s : Finset ℕ => ∑' δ, trunc x s δ) atTop
      (𝓝 (∑' δ : Diagram, x ^ size δ)) := by
    refine tendsto_tsum_of_dominated_convergence (diagram_summable h0 h1) (fun δ => ?_)
      (Eventually.of_forall fun s δ => ?_)
    · show Tendsto (fun s => trunc x s δ) atTop (𝓝 (x ^ size δ))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop δ.support] with s hs
      exact (ite_eq_left (show δ.support ⊆ s from hs)).symm
    · show ‖trunc x s δ‖ ≤ x ^ size δ
      unfold trunc
      split_ifs
      · exact (Real.norm_of_nonneg (pow_nonneg h0 _)).le
      · rw [norm_zero]
        exact pow_nonneg h0 _
  exact key.congr fun s => (trunc_hasSum h0 h1 s).tsum_eq

theorem level_eq (b : ℝ) (k : ℕ) : ThermalCircle.level b 1 k = Real.exp (-b) ^ (k + 1) := by
  rw [ThermalCircle.level, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- At `x = e^{-b}` the diagram sum is the inverse of the Dedekind product
`φ(b) = ∏_{k ≥ 1} (1 - e^{-b k})` of `ThermalEta`. -/
theorem diagrams_euler {b : ℝ} (hb : 0 < b) :
    ∑' δ : Diagram, Real.exp (-b) ^ size δ = (ThermalCircle.euler b)⁻¹ := by
  have h0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have h1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm := (ThermalCircle.euler_product hb).mul (euler_diagrams h0 h1)
  have e : (fun k : ℕ => (1 - ThermalCircle.level b 1 k) * (1 - Real.exp (-b) ^ (k + 1))⁻¹) =
      fun _ => (1 : ℝ) := by
    funext k
    rw [level_eq, mul_inv_cancel₀ (sub_pos.mpr (pow_lt_one₀ h0 h1 (Nat.succ_ne_zero k))).ne']
  have h1' : HasProd
      (fun k : ℕ => (1 - ThermalCircle.level b 1 k) * (1 - Real.exp (-b) ^ (k + 1))⁻¹) 1 := by
    rw [e]
    exact hasProd_one
  exact eq_inv_of_mul_eq_one_right (hm.unique h1')

theorem euler_pos {b : ℝ} (hb : 0 < b) : 0 < ThermalCircle.euler b := by
  have h0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have h1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle := (diagram_summable h0 h1).le_tsum 0 fun δ _ => pow_nonneg h0 (size δ)
  rw [diagrams_euler hb, size_zero, pow_zero] at hle
  exact inv_pos.mp (lt_of_lt_of_le one_pos hle)

/-! ## The bosonic form of the limit -/

/-- The large-`N` limit of Migdal's torus partition function: the U(1) flux sum over the square
of the Dedekind product, a compact chiral charge and two free chiral bosons. -/
def stringZ (t : ℝ) : ℝ := (∑' m : ℤ, Winding.fluxWeight t m) / ThermalCircle.euler (t / 2) ^ 2

/-- Migdal's partition function of U(N) on a torus converges to `stringZ`. -/
theorem torusZ_tendsto_bosons {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => torusZ N t) atTop (𝓝 (stringZ t)) := by
  have h := torusZ_tendsto_sectors ht
  rw [limit_tsum ht, diagrams_euler (half_pos ht), inv_pow, ← div_eq_mul_inv] at h
  exact h

/-- The same limit with Dedekind's `η` at `τ = i t/(4π)`. -/
theorem stringZ_dedekind (t : ℝ) :
    stringZ t = (∑' m : ℤ, Winding.fluxWeight t m) * Real.exp (-(t / 24)) /
      ThermalCircle.dedekind (t / 2) ^ 2 := by
  have e : Real.exp (-(t / 2) / 24) ^ 2 = Real.exp (-(t / 24)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [stringZ, ThermalCircle.dedekind, mul_pow, e, mul_comm _ (Real.exp (-(t / 24))),
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **The modular form of the limit.** The flux–instanton duality of `θ` and the modular
transformation of `η` rewrite the limit in the dual variable `8π²/t`. -/
theorem stringZ_modular {t : ℝ} (ht : 0 < t) :
    stringZ t = Real.sqrt (t / (8 * π)) * Real.exp (2 * π ^ 2 / (3 * t) - t / 24) *
      (∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / t))) /
        ThermalCircle.euler (8 * π ^ 2 / t) ^ 2 := by
  have hb : 0 < t / 2 := half_pos ht
  have hθ : ∑' m : ℤ, Winding.fluxWeight t m =
      Real.sqrt (2 * π / t) * ∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / t)) :=
    Winding.flux_instanton ht
  have hex := ThermalCircle.exchange hb
  have hdual : ModularSpectrum.dual (t / 2) = 8 * π ^ 2 / t := by
    unfold ModularSpectrum.dual
    rw [div_div_eq_mul_div]
    ring
  rw [hdual, ThermalCircle.dedekind, ThermalCircle.dedekind] at hex
  have hE : 0 < ThermalCircle.euler (t / 2) := euler_pos hb
  have hE' : 0 < ThermalCircle.euler (8 * π ^ 2 / t) := euler_pos (by positivity)
  have hsq := congrArg (· ^ 2) hex
  simp only [mul_pow] at hsq
  have hr : Real.sqrt (t / 2 / (2 * π)) ^ 2 = t / (4 * π) := by
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ t / 2 / (2 * π) by positivity)]
    ring
  have e1 : Real.exp (-(8 * π ^ 2 / t) / 24) ^ 2 = Real.exp (-(2 * π ^ 2 / (3 * t))) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-(t / 2) / 24) ^ 2 = Real.exp (-(t / 24)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, hr, Real.exp_neg, Real.exp_neg] at hsq
  have hE'2 : ThermalCircle.euler (8 * π ^ 2 / t) ^ 2 =
      t / (4 * π) * (Real.exp (2 * π ^ 2 / (3 * t)) / Real.exp (t / 24)) *
        ThermalCircle.euler (t / 2) ^ 2 := by
    have ha : Real.exp (2 * π ^ 2 / (3 * t)) * (Real.exp (2 * π ^ 2 / (3 * t)))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.exp_pos _).ne'
    calc ThermalCircle.euler (8 * π ^ 2 / t) ^ 2
        = Real.exp (2 * π ^ 2 / (3 * t)) * ((Real.exp (2 * π ^ 2 / (3 * t)))⁻¹ *
            ThermalCircle.euler (8 * π ^ 2 / t) ^ 2) := by rw [← mul_assoc, ha, one_mul]
      _ = Real.exp (2 * π ^ 2 / (3 * t)) * (t / (4 * π) * ((Real.exp (t / 24))⁻¹ *
            ThermalCircle.euler (t / 2) ^ 2)) := by rw [hsq]
      _ = t / (4 * π) * (Real.exp (2 * π ^ 2 / (3 * t)) / Real.exp (t / 24)) *
            ThermalCircle.euler (t / 2) ^ 2 := by ring
  have hs : Real.sqrt (2 * π / t) * (t / (4 * π)) = Real.sqrt (t / (8 * π)) := by
    have h4 : (0 : ℝ) ≤ t / (4 * π) := by positivity
    have h2 : (0 : ℝ) ≤ 2 * π / t := by positivity
    rw [← Real.sqrt_sq h4, ← Real.sqrt_mul h2]
    congr 1
    rw [div_pow, div_mul_div_comm, div_eq_div_iff (b := t * (4 * π) ^ 2) (d := 8 * π)
      (by positivity) (by positivity)]
    ring
  unfold stringZ
  rw [hθ, div_eq_div_iff (pow_pos hE 2).ne' (pow_pos hE' 2).ne', ← hs,
    Real.exp_sub, hE'2]
  ring

/-! ## Small area -/

/-- As `τ → ∞` the flux sum tends to `1`: only the zero flux survives. -/
theorem flux_tendsto_one :
    Tendsto (fun τ : ℝ => ∑' m : ℤ, Winding.fluxWeight τ m) atTop (𝓝 1) := by
  have key : Tendsto (fun τ : ℝ => ∑' m : ℤ, Winding.fluxWeight τ m) atTop
      (𝓝 (∑' m : ℤ, if m = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (Winding.fluxWeight_summable one_pos)
      (fun m => ?_) ?_
    · by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left rfl]
        simp only [Winding.fluxWeight_zero]
        exact tendsto_const_nhds
      · rw [ite_eq_right hm]
        have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        have hc : 0 < (m : ℝ) ^ 2 / 2 := by
          have h := pow_pos (abs_pos.mpr hm') 2
          rw [sq_abs] at h
          linarith
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)
    · filter_upwards [eventually_ge_atTop 1] with τ hτ m
      rw [Real.norm_of_nonneg (Winding.fluxWeight_pos _ _).le]
      unfold Winding.fluxWeight
      apply Real.exp_le_exp.mpr
      have : 0 ≤ (m : ℝ) ^ 2 / 2 := by positivity
      nlinarith
  rw [tsum_ite_eq] at key
  exact key

theorem size_pos {δ : Diagram} (h : δ ≠ 0) : 0 < size δ := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr h
  have hle : δ j * (j + 1) ≤ size δ :=
    Finset.single_le_sum (f := fun j => δ j * (j + 1)) (fun _ _ => Nat.zero_le _) hj
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    j.succ_pos) hle

/-- As `b → ∞` the diagram sum at `e^{-b}` tends to `1`: only the empty diagram survives. -/
theorem diagrams_tendsto_one :
    Tendsto (fun b : ℝ => ∑' δ : Diagram, Real.exp (-b) ^ size δ) atTop (𝓝 1) := by
  have h0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have key : Tendsto (fun b : ℝ => ∑' δ : Diagram, Real.exp (-b) ^ size δ) atTop
      (𝓝 (∑' δ : Diagram, if δ = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (diagram_summable h0 h1) (fun δ => ?_) ?_
    · by_cases hδ : δ = 0
      · subst hδ
        rw [ite_eq_left rfl, size_zero]
        simp only [pow_zero]
        exact tendsto_const_nhds
      · rw [ite_eq_right hδ]
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.pow (size δ)
        rwa [zero_pow (size_pos hδ).ne'] at h
    · filter_upwards [eventually_ge_atTop 1] with b hb δ
      rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) _
  rw [tsum_ite_eq] at key
  exact key

/-- **Cardy growth.** As the area goes to zero, the limit grows like `√(t/(8π)) e^{2π²/(3t)}`, the
high-temperature growth of two chiral bosons, a conformal field theory of central charge two. -/
theorem stringZ_small_area :
    Tendsto (fun t => stringZ t / (Real.sqrt (t / (8 * π)) * Real.exp (2 * π ^ 2 / (3 * t))))
      (𝓝[>] 0) (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hA : Tendsto (fun t : ℝ => 4 * π ^ 2 / t) (𝓝[>] 0) atTop :=
    (hinv.const_mul_atTop (show (0 : ℝ) < 4 * π ^ 2 by positivity)).congr fun t =>
      (div_eq_mul_inv _ _).symm
  have hB : Tendsto (fun t : ℝ => 8 * π ^ 2 / t) (𝓝[>] 0) atTop :=
    (hinv.const_mul_atTop (show (0 : ℝ) < 8 * π ^ 2 by positivity)).congr fun t =>
      (div_eq_mul_inv _ _).symm
  have hF := flux_tendsto_one.comp hA
  have hD := diagrams_tendsto_one.comp hB
  have hE : Tendsto (fun t : ℝ => Real.exp (-(t / 24))) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(t / 24))).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hlim := (hE.mul hF).mul (hD.pow 2)
  rw [mul_one, one_pow, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hS : ∑' m : ℤ, Winding.fluxWeight (4 * π ^ 2 / t) m =
      ∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / t)) := by
    refine tsum_congr fun n => ?_
    rw [Winding.fluxWeight]
    congr 1
    ring
  have hRA : Real.sqrt (t / (8 * π)) * Real.exp (2 * π ^ 2 / (3 * t)) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne'
  show Real.exp (-(t / 24)) * (∑' m : ℤ, Winding.fluxWeight (4 * π ^ 2 / t) m) *
      (∑' δ : Diagram, Real.exp (-(8 * π ^ 2 / t)) ^ size δ) ^ 2 =
    stringZ t / (Real.sqrt (t / (8 * π)) * Real.exp (2 * π ^ 2 / (3 * t)))
  rw [hS, diagrams_euler (b := 8 * π ^ 2 / t) (by positivity), stringZ_modular ht', Real.exp_sub,
    Real.exp_neg]
  rw [show Real.sqrt (t / (8 * π)) * (Real.exp (2 * π ^ 2 / (3 * t)) / Real.exp (t / 24)) *
      (∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / t))) /
        ThermalCircle.euler (8 * π ^ 2 / t) ^ 2 =
      (Real.sqrt (t / (8 * π)) * Real.exp (2 * π ^ 2 / (3 * t))) *
        ((Real.exp (t / 24))⁻¹ * (∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / t))) /
          ThermalCircle.euler (8 * π ^ 2 / t) ^ 2) by ring, mul_div_cancel_left₀ _ hRA]
  ring

end
end Theory.EuclideanWord.Strings
