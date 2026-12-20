import math.SmoothedLimitApprox

/-!
# Time integrals of the interaction picture are approximable by slice words

Short intervals are handled by freezing the source slice and the free evolution
inside the interaction, which leaves a time average of the backward evolution.
The error is uniform over all systems. Riemann sums then cover a whole interval,
first for a fixed superposition of slice words and then for any uniformly
Lipschitz family of approximable vectors.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary WightmanDomain SpatialSource MeasureTheory intervalIntegral Set
open scoped InnerProductSpace Interval

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] {J : Source X}

/-- Approximations on all sufficiently short intervals add up over a long one. -/
theorem approx_integral (v : ℝ → (Q : System X) → Q.E) {α β : ℝ} (hαβ : α ≤ β)
    (hc : ∀ Q, Continuous fun t => v t Q)
    (loc : ∀ ε > 0, ∃ δ > 0, ∀ c d, α ≤ c → c ≤ d → d ≤ β → d - c ≤ δ →
      ∃ w, Approx J w ∧ ∀ Q, ‖(∫ t in c..d, v t Q) - w Q‖ ≤ ε * (d - c)) :
    Approx J (fun Q => ∫ t in α..β, v t Q) := by
  apply approx_of_near
  intro ε hε
  have hb : 0 < β - α + 1 := by linarith
  obtain ⟨δ, hδ, h⟩ := loc (ε / (β - α + 1)) (div_pos hε hb)
  obtain ⟨N, hN⟩ := exists_nat_gt ((β - α) / δ)
  have hN0 : (0:ℝ) < N := (div_nonneg (by linarith) hδ.le).trans_lt hN
  let a : ℕ → ℝ := fun k => α + k * ((β - α) / N)
  have hw : 0 ≤ (β - α) / N := div_nonneg (by linarith) hN0.le
  have step (k : ℕ) : a (k+1) - a k = (β - α) / N := by
    simp only [a]
    push_cast
    ring
  have hstep : (β - α) / N ≤ δ := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have lower (k : ℕ) : α ≤ a k := le_add_of_nonneg_right (mul_nonneg k.cast_nonneg hw)
  have upper (k : ℕ) (hk : k ≤ N) : a k ≤ β := by
    have e : (N:ℝ) * ((β - α) / N) = β - α := mul_div_cancel₀ _ hN0.ne'
    have m := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ N by exact_mod_cast hk) hw
    simp only [a]
    linarith
  have pick (k : ℕ) : ∃ w : (Q : System X) → Q.E, Approx J w ∧
      (k < N → ∀ Q, ‖(∫ t in a k..a (k+1), v t Q) - w Q‖ ≤ ε / (β - α + 1) * (a (k+1) - a k)) := by
    by_cases hk : k < N
    · obtain ⟨w, hw', e⟩ := h (a k) (a (k+1)) (lower k) (by linarith [step k]) (upper (k+1) hk)
        (by rw [step]; exact hstep)
      exact ⟨w, hw', fun _ => e⟩
    · exact ⟨fun _ => 0, approx_zero J, fun h => absurd h hk⟩
  choose W hW using pick
  refine ⟨fun Q => ∑ k ∈ Finset.range N, W k Q, Approx.sum _ fun k _ => (hW k).1, fun Q => ?_⟩
  have a0 : a 0 = α := by simp [a]
  have aN : a N = β := by
    simp only [a]
    rw [mul_div_cancel₀ _ hN0.ne']
    ring
  have sum : ∑ k ∈ Finset.range N, ∫ t in a k..a (k+1), v t Q = ∫ t in α..β, v t Q := by
    rw [sum_integral_adjacent_intervals fun k _ => (hc Q).intervalIntegrable _ _, a0, aN]
  rw [← sum, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range N, ((∫ t in a k..a (k+1), v t Q) - W k Q)‖
      ≤ ∑ k ∈ Finset.range N, ε / (β - α + 1) * (a (k+1) - a k) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (hW k).2 (Finset.mem_range.mp hk) Q)
    _ = ε / (β - α + 1) * (β - α) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub a, a0, aN]
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hb]
        nlinarith

variable [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]

theorem slab_bound (α β : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, slab J t ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
    ((cost_cont J (f := fun _ => (1:ℝ)) continuous_const).continuousOn)
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  have := hC t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (slab_nonneg J t)] at this
  exact this.trans (le_max_left _ _)

/-- Nearby slices of the source give nearby smeared probes in every system. -/
theorem smear_close : ∀ η > 0, ∃ δ > 0, ∀ s t : ℝ, |s - t| < δ → ∀ Q : System X,
    ‖smear J Q.M.A s - smear J Q.M.A t‖ ≤ η := by
  intro η hη
  set V := (volume : Measure X).real (region J)
  have hV : 0 ≤ V := measureReal_nonneg
  have u := J.property.2.uniformContinuous_of_continuous J.property.1.continuous
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp u (η / (V + 1)) (by positivity)
  refine ⟨δ, hδ, fun s t hst Q => ?_⟩
  have e : smear J Q.M.A s - smear J Q.M.A t =
      ∫ x in region J, (J.val (s,x) - J.val (t,x)) • Q.M.A x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [away J s hx, away J t hx])]
    rw [smear, smear, ← integral_sub (smear_int J Q.cont s) (smear_int J Q.cont t)]
    congr 1
    funext x
    rw [sub_smul]
  rw [e]
  refine (norm_setIntegral_le_of_norm_le_const (compact J).measure_lt_top
    (C := η / (V + 1)) (fun x _ => ?_)).trans ?_
  · rw [norm_smul]
    have d : dist ((s,x) : ℝ × X) (t,x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact hst
    exact (mul_le_of_le_one_right (norm_nonneg _) (Q.M.contraction x)).trans
      (dist_eq_norm (J.val (s,x)) (J.val (t,x)) ▸ (hu d)).le
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith

theorem phase_close (α β : ℝ) : ∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc α β, ∀ t ∈ Icc α β,
    |s - t| < δ → ‖bandPhase s - bandPhase t‖ ≤ η := by
  intro η hη
  have u := (isCompact_Icc (a := α) (b := β)).uniformContinuousOn_of_continuous
    bandPhase_cont.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp u η hη
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  rw [← dist_eq_norm]
  exact (hu s hs t ht (by rwa [Real.dist_eq])).le

theorem pulse_le (Q : System X) (t : ℝ) (x : Q.E) :
    ‖ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t x‖ ≤ slab J t * ‖x‖ :=
  ((ScatteringResponse.pulse _ _ t).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    ((ScatteringResponse.pulse_bound _ _ t).trans (Q.M.smear_norm J t)) (norm_nonneg _))

theorem evolve_close (Q : System X) (p : Words (Option ℝ)) (s t : ℝ) :
    ‖(Sample.time Q.cyclic).U s (Q.M.svector J p) - (Sample.time Q.cyclic).U t (Q.M.svector J p)‖ ≤
      ‖bandPhase s - bandPhase t‖ * packetWeight J p := by
  rw [Q.M.svector_pre J p, Sample.bandPhase_apply, Sample.bandPhase_apply, ← sub_apply, ← map_sub]
  exact ((Q.M.cc _).le_opNorm _).trans (mul_le_mul ((Q.M.cc_bound _)) (Q.M.spreVector_le J p)
    (norm_nonneg _) (norm_nonneg _))

theorem pulse_cont (Q : System X) (x : Q.E) :
    Continuous fun t => ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t x :=
  ScatteringResponse.regular _ _ (smear_regular J Q.cont) x

/-- Freezing the slice and the free evolution at the start of a short interval
leaves a time average of the backward evolution. -/
theorem freeze (Q : System X) (x : Q.E) (c d : ℝ) :
    (∫ t in c..d, ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t x) -
      (-Complex.I) • Q.M.cc (average c d) (smear J Q.M.A c ((Sample.time Q.cyclic).U c x)) =
    (-Complex.I) • ∫ t in c..d, (Sample.time Q.cyclic).U (-t)
      (smear J Q.M.A t ((Sample.time Q.cyclic).U t x) -
        smear J Q.M.A c ((Sample.time Q.cyclic).U c x)) := by
  have i₁ : IntervalIntegrable (fun t => (Sample.time Q.cyclic).U (-t)
      (smear J Q.M.A t ((Sample.time Q.cyclic).U t x))) volume c d :=
    ((SchrodingerMath.Interaction.rotate_regular (Sample.time Q.cyclic)
      (smear_regular J Q.cont)) x).intervalIntegrable _ _
  have i₂ := Sample.back_int Q.cyclic (smear J Q.M.A c ((Sample.time Q.cyclic).U c x)) c d
  rw [Sample.average_apply Q.cyclic]
  simp only [ScatteringResponse.pulse_apply, intervalIntegral.integral_smul, map_sub]
  rw [← smul_sub, integral_sub i₁ i₂]

theorem freeze_bound (Q : System X) (p : Words (Option ℝ)) (c t : ℝ) :
    ‖(Sample.time Q.cyclic).U (-t)
      (smear J Q.M.A t ((Sample.time Q.cyclic).U t (Q.M.svector J p)) -
        smear J Q.M.A c ((Sample.time Q.cyclic).U c (Q.M.svector J p)))‖ ≤
      ‖smear J Q.M.A t - smear J Q.M.A c‖ * packetWeight J p +
        slab J c * (‖bandPhase t - bandPhase c‖ * packetWeight J p) := by
  rw [LinearIsometryEquiv.norm_map]
  have split : smear J Q.M.A t ((Sample.time Q.cyclic).U t (Q.M.svector J p)) -
      smear J Q.M.A c ((Sample.time Q.cyclic).U c (Q.M.svector J p)) =
      (smear J Q.M.A t - smear J Q.M.A c) ((Sample.time Q.cyclic).U t (Q.M.svector J p)) +
        smear J Q.M.A c ((Sample.time Q.cyclic).U t (Q.M.svector J p) -
          (Sample.time Q.cyclic).U c (Q.M.svector J p)) := by
    simp only [sub_apply, map_sub]
    abel
  rw [split]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((smear J Q.M.A t - smear J Q.M.A c).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map]
    exact Q.M.svector_le J p
  · exact (Q.M.smear_apply_le J c _).trans
      (mul_le_mul_of_nonneg_left (evolve_close Q p t c) (slab_nonneg J c))

/-- The interaction-picture integral of a fixed superposition of slice words. -/
theorem approx_pulse_packet (p : Words (Option ℝ)) {α β : ℝ} (hαβ : α ≤ β) :
    Approx J (fun Q => ∫ t in α..β,
      ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t (Q.M.svector J p)) := by
  refine approx_integral _ hαβ (fun Q => pulse_cont Q _) fun ε hε => ?_
  obtain ⟨C, hC, hCb⟩ := slab_bound (J := J) α β
  have hP := packetWeight_nonneg J p
  obtain ⟨δ₁, hδ₁, h₁⟩ := smear_close (J := J) (ε / (2 * (packetWeight J p + 1))) (frac_pos hP hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := phase_close α β (ε / (2 * (C * packetWeight J p + 1)))
    (frac_pos (mul_nonneg hC hP) hε)
  refine ⟨min δ₁ δ₂ / 2, by positivity, fun c d hc hcd hd hδ => ?_⟩
  refine ⟨fun Q => (-Complex.I) • Q.M.cc (average c d)
      (smear J Q.M.A c ((Sample.time Q.cyclic).U c (Q.M.svector J p))),
    (atom p c d c c).smul (-Complex.I), fun Q => ?_⟩
  rw [freeze, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have cI : c ∈ Icc α β := ⟨hc, by linarith⟩
  have bound : ∀ t ∈ Ι c d, ‖(Sample.time Q.cyclic).U (-t)
      (smear J Q.M.A t ((Sample.time Q.cyclic).U t (Q.M.svector J p)) -
        smear J Q.M.A c ((Sample.time Q.cyclic).U c (Q.M.svector J p)))‖ ≤ ε := by
    intro t ht
    rw [uIoc_of_le hcd] at ht
    have hm : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have htc : |t - c| < min δ₁ δ₂ := by
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have tI : t ∈ Icc α β := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (freeze_bound Q p c t).trans ?_
    have a₁ := mul_le_mul_of_nonneg_right (h₁ t c (htc.trans_le (min_le_left _ _)) Q) hP
    have a₂ := mul_le_mul (hCb c cI) (mul_le_mul_of_nonneg_right
      (h₂ t tI c cI (htc.trans_le (min_le_right _ _))) hP)
      (mul_nonneg (norm_nonneg _) hP) hC
    calc _ ≤ ε / (2 * (packetWeight J p + 1)) * packetWeight J p +
          C * (ε / (2 * (C * packetWeight J p + 1)) * packetWeight J p) := add_le_add a₁ a₂
      _ = packetWeight J p * (ε / (2 * (packetWeight J p + 1))) +
          (C * packetWeight J p) * (ε / (2 * (C * packetWeight J p + 1))) := by ring
      _ ≤ ε / 2 + ε / 2 := add_le_add (frac_le hP hε) (frac_le (mul_nonneg hC hP) hε)
      _ = ε := add_halves ε
  refine (norm_integral_le_of_norm_le_const bound).trans_eq ?_
  rw [abs_of_nonneg (by linarith)]

/-- The interaction-picture integral of a uniformly Lipschitz family of approximable vectors. -/
theorem approx_pulse_path (ψ : ℝ → (Q : System X) → Q.E) {α β : ℝ} (hαβ : α ≤ β)
    (cont : ∀ Q, Continuous fun t => ψ t Q)
    (app : ∀ t ∈ Icc α β, Approx J (ψ t))
    {K : ℝ} (hK : 0 ≤ K)
    (lip : ∀ Q, ∀ s ∈ Icc α β, ∀ t ∈ Icc α β, ‖ψ t Q - ψ s Q‖ ≤ K * |t - s|) :
    Approx J (fun Q => ∫ t in α..β,
      ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t (ψ t Q)) := by
  refine approx_integral _ hαβ (fun Q => ((ScatteringResponse.regular _ _
    (smear_regular J Q.cont)).apply (cont Q))) fun ε hε => ?_
  obtain ⟨C, hC, hCb⟩ := slab_bound (J := J) α β
  set e := ε / (2 * (C + 1))
  have he : 0 < e := frac_pos hC hε
  refine ⟨e / (K + 1), div_pos he (by linarith), fun c d hc hcd hd hδ => ?_⟩
  have cI : c ∈ Icc α β := ⟨hc, by linarith⟩
  obtain ⟨p, hp⟩ := app c cI e he
  refine ⟨_, approx_pulse_packet p hcd, fun Q => ?_⟩
  have i₁ : IntervalIntegrable (fun t => ScatteringResponse.pulse (Sample.time Q.cyclic)
      (smear J Q.M.A) t (ψ t Q)) volume c d :=
    ((ScatteringResponse.regular _ _ (smear_regular J Q.cont)).apply (cont Q)).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun t => ScatteringResponse.pulse (Sample.time Q.cyclic)
      (smear J Q.M.A) t (Q.M.svector J p)) volume c d :=
    (pulse_cont Q _).intervalIntegrable _ _
  show ‖(∫ t in c..d, ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t (ψ t Q)) -
    ∫ t in c..d, ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t
      (Q.M.svector J p)‖ ≤ ε * (d - c)
  rw [← integral_sub i₁ i₂]
  have bound : ∀ t ∈ Ι c d, ‖ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t
      (ψ t Q) - ScatteringResponse.pulse (Sample.time Q.cyclic) (smear J Q.M.A) t
      (Q.M.svector J p)‖ ≤ ε := by
    intro t ht
    rw [uIoc_of_le hcd] at ht
    have tI : t ∈ Icc α β := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← map_sub]
    refine (pulse_le Q t _).trans ?_
    have near : ‖ψ t Q - Q.M.svector J p‖ ≤ 2 * e := by
      have k : ‖ψ t Q - ψ c Q‖ ≤ e := by
        refine (lip Q c cI t tI).trans ?_
        rw [abs_of_nonneg (by linarith [ht.1])]
        calc K * (t - c) ≤ K * (e / (K + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK
          _ ≤ e := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith)]
              nlinarith
      calc ‖ψ t Q - Q.M.svector J p‖ = ‖(ψ t Q - ψ c Q) + (ψ c Q - Q.M.svector J p)‖ := by
            congr 1; abel
        _ ≤ e + e := (norm_add_le _ _).trans (add_le_add k (hp Q))
        _ = 2 * e := by ring
    calc slab J t * ‖ψ t Q - Q.M.svector J p‖ ≤ C * (2 * e) :=
          mul_le_mul (hCb t tI) near (norm_nonneg _) hC
      _ = 2 * (C * e) := by ring
      _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left (frac_le hC hε) (by norm_num)
      _ = ε := by ring
  refine (norm_integral_le_of_norm_le_const bound).trans_eq ?_
  rw [abs_of_nonneg (by linarith)]

end
end Theory.EuclideanWord
