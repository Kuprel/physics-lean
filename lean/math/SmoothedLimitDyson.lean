import math.SmoothedLimitRiemann
import math.EuclideanWordDuality

/-!
# The driven response is approximable by slice words in every system at once

Each Dyson term is approximable, and it moves with its final time at a rate that
does not depend on the system. The terms decay factorially with a constant fixed
by the source, so the outgoing vector and the response are approximable too.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary WightmanDomain SpatialSource MeasureTheory intervalIntegral Set
open Filter Topology
open scoped InnerProductSpace Interval

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]

/-- The Dyson term of order `n`, started at time `-R`, in the system `Q`. -/
abbrev dyson (J : Source X) (Q : System X) (R : ℝ) (n : ℕ) (t : ℝ) : Q.E :=
  SchrodingerMath.Series.term (ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A))
    (-R) Q.M.Ω n t

variable {J : Source X}

theorem dyson_cont (Q : System X) (R : ℝ) (n : ℕ) : Continuous (dyson J Q R n) :=
  SchrodingerMath.Series.term_cont (-R) Q.M.Ω
    (ScatteringResponse.regular _ _ (smear_regular J Q.cont)) n

theorem pulse_norm_le (Q : System X) (t : ℝ) :
    ‖ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t‖ ≤ slab J t :=
  (ScatteringResponse.pulse_bound _ _ t).trans (Q.M.smear_norm J t)

/-- The factorial bound holds with one constant for every system. -/
theorem dyson_le (Q : System X) {R C : ℝ} (hC : 0 ≤ C) (hCb : ∀ t ∈ Icc (-R) R, slab J t ≤ C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-R) R) :
    ‖dyson J Q R n t‖ ≤ (2 * R * C) ^ n / n.factorial := by
  have b : ∀ u ∈ uIcc (-R) t,
      ‖ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) u‖ ≤ C := by
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    exact (pulse_norm_le Q u).trans (hCb u ⟨hu.1, hu.2.trans ht.2⟩)
  refine (SchrodingerMath.Series.estimate (-R) Q.M.Ω n t hC b).trans ?_
  rw [Q.M.normalized, mul_one]
  gcongr
  rw [abs_of_nonneg (mul_nonneg (by linarith [ht.1]) hC)]
  exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hC

theorem dyson_lip (Q : System X) {R C : ℝ} (hC : 0 ≤ C) (hCb : ∀ t ∈ Icc (-R) R, slab J t ≤ C)
    (n : ℕ) {s t : ℝ} (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R) :
    ‖dyson J Q R (n+1) t - dyson J Q R (n+1) s‖ ≤
      C * ((2 * R * C) ^ n / n.factorial) * |t - s| := by
  have hc : Continuous fun u => ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) u
      (dyson J Q R n u) :=
    (ScatteringResponse.regular _ _ (smear_regular J Q.cont)).apply (dyson_cont Q R n)
  show ‖(∫ u in -R..t, ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) u
      (dyson J Q R n u)) - ∫ u in -R..s, ScatteringResponse.pulse (Sample.time Q.cyclic)
      (smear J Q.M.A) u (dyson J Q R n u)‖ ≤ _
  rw [integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  refine norm_integral_le_of_norm_le_const fun u hu => ?_
  have hu' : u ∈ Icc (-R) R := by
    have m := uIoc_subset_uIcc hu
    rw [mem_uIcc] at m
    rcases m with m | m
    · exact ⟨hs.1.trans m.1, m.2.trans ht.2⟩
    · exact ⟨ht.1.trans m.1, m.2.trans hs.2⟩
  exact ((ScatteringResponse.pulse _ _ u).le_opNorm _).trans
    (mul_le_mul ((pulse_norm_le Q u).trans (hCb u hu')) (dyson_le Q hC hCb n hu')
      (norm_nonneg _) hC)

theorem dyson_lipschitz {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hCb : ∀ t ∈ Icc (-R) R, slab J t ≤ C) (n : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ Q : System X, ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
      ‖dyson J Q R n t - dyson J Q R n s‖ ≤ K * |t - s| := by
  cases n with
  | zero =>
    refine ⟨0, le_rfl, fun Q s _ t _ => ?_⟩
    show ‖Q.M.Ω - Q.M.Ω‖ ≤ 0 * |t - s|
    simp
  | succ n =>
    exact ⟨C * ((2 * R * C) ^ n / n.factorial),
      mul_nonneg hC (div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) hC) n)
        (Nat.cast_nonneg _)),
      fun Q s hs t ht => dyson_lip Q hC hCb n hs ht⟩

/-- Every Dyson term is approximable by slice words. -/
theorem approx_dyson {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hCb : ∀ t ∈ Icc (-R) R, slab J t ≤ C) (n : ℕ) :
    ∀ t ∈ Icc (-R) R, Approx J (fun Q => dyson J Q R n t) := by
  induction n with
  | zero =>
    intro t _
    have h := approx_svector J (ket [])
    simp only [Sample.svector_vacuum] at h
    exact h
  | succ n ih =>
    intro t ht
    obtain ⟨K, hK, lip⟩ := dyson_lipschitz hR hC hCb n
    exact approx_pulse_path (fun u Q => dyson J Q R n u) ht.1 (fun Q => dyson_cont Q R n)
      (fun u hu => ih u ⟨hu.1, hu.2.trans ht.2⟩) hK
      (fun Q s hs u hu => lip Q s ⟨hs.1, hs.2.trans ht.2⟩ u ⟨hu.1, hu.2.trans ht.2⟩)

theorem out_eq (Q : System X) {R : ℝ} (h : Covers J R) :
    ScatteringResponse.out (Sample.time Q.cyclic) (smear J Q.M.A) Q.M.Ω =
      ∑' n, dyson J Q R n R := by
  rw [ScatteringResponse.at_radius _ _ (smear_regular J Q.cont) (smear_off J Q.M.A h)]
  exact (ScatteringResponse.series _ _ (smear_regular J Q.cont) Q.M.Ω R).tsum_eq.symm

/-- The whole outgoing vector is approximable by slice words. -/
theorem approx_out :
    Approx J (fun Q => ScatteringResponse.out (Sample.time Q.cyclic) (smear J Q.M.A) Q.M.Ω) := by
  obtain ⟨R, hR, h⟩ := covered J
  obtain ⟨C, hC, hCb⟩ := slab_bound (J := J) (-R) R
  apply approx_of_near
  intro ε hε
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add fun n => (2 * R * C) ^ n / n.factorial).eventually
    (Iic_mem_nhds hε)).exists
  have hRR : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  refine ⟨fun Q => ∑ n ∈ Finset.range N, dyson J Q R n R,
    Approx.sum _ fun n _ => approx_dyson hR.le hC hCb n R hRR, fun Q => ?_⟩
  have hs : Summable (fun n => dyson J Q R n R) :=
    SchrodingerMath.Series.summable (-R) Q.M.Ω
      (ScatteringResponse.regular _ _ (smear_regular J Q.cont)) R
  rw [out_eq Q h, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  exact (tsum_of_norm_bounded ((summable_nat_add_iff N).mpr
    (Real.summable_pow_div_factorial (2 * R * C))).hasSum
    fun n => dyson_le Q hC hCb (n + N) hRR).trans (Set.mem_Iic.mp hN)

/-- One finite superposition of slice words, chosen from the source alone, reproduces
the smooth response of every cyclic system to within any tolerance. -/
theorem sources_near (J : Source X) : ∀ ε > 0, ∃ p : Words (Option ℝ), ∀ Q : System X,
    ‖Sample.sources Q.cyclic J - ⟪Q.M.Ω, Q.M.svector J p⟫_ℂ‖ ≤ ε := by
  intro ε hε
  obtain ⟨p, hp⟩ := approx_out (J := J) ε hε
  refine ⟨p, fun Q => ?_⟩
  rw [Sample.sources, functional, ScatteringResponse.response, ← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [Q.M.normalized, one_mul]
  exact hp Q

end
end Theory.EuclideanWord
