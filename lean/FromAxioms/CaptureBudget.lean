import FromAxioms.Landauer

/-!
# Capture, finite heat baths and the allowed transfers

Assume that the total exterior entropy loss is accounted for in a finite
unitary experiment, the bath energy is paid for by the increase in mass, and
the temperature is evaluated at a positive mass no later than the midpoint.
The inverse Schwarzschild temperature is linear, so the midpoint bound is
exact even for finite jumps. No entropy law for the horizon enters this step.

Which transfers are possible remains separate. In the comparison register
capture at a specified area is exactly as strong as the desired count bound.
-/
namespace FromAxioms.CaptureBudget
open Real AreaCapacity Landauer Filter Topology
noncomputable section
variable {G ℏ A a b s : ℝ} {R : Region}

def Step (G ℏ a b s : ℝ) : Prop :=
  a ≤ b ∧ ∃ t q, 0 < t ∧ 2 * t ≤ a + b ∧ q ≤ b - a ∧
    FiniteStep (hawking G ℏ t) s q

theorem step (hg : 0 < G) (hh : 0 < ℏ) (h : Step G ℏ a b s) :
    s ≤ Scales.entropy G ℏ 1 1 b - Scales.entropy G ℏ 1 1 a := by
  obtain ⟨hab,t,q,ht,hm,hq,hstep⟩ := h
  have hc := (step_cost (hawking_pos hg hh ht) hstep).trans hq
  rw [hawking_eq hg ht, Scales.temperature] at hc
  simp only [one_pow, mul_one, ← mul_div_right_comm] at hc
  have bound := (div_le_iff₀ (by positivity)).mp hc
  simp only [Scales.entropy, one_mul, mul_one, ← sub_div]
  apply (le_div_iff₀ hh).mpr
  have hdiff := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (b - a) * (4 * π * G) by have := sub_nonneg.mpr hab; positivity)
  linarith

theorem finite_budget (hg : 0 < G) (hh : 0 < ℏ) (m loss : ℕ → ℝ) (n : ℕ)
    (steps : ∀ i < n, Step G ℏ (m i) (m (i + 1)) (loss i)) :
    ∑ i ∈ Finset.range n, loss i ≤
      (Scales.area G 1 (m n) - Scales.area G 1 (m 0)) / (4 * (G * ℏ)) := by
  have h := Finset.sum_le_sum (s := Finset.range n) fun i hi =>
    step hg hh (steps i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub (fun i => Scales.entropy G ℏ 1 1 (m i))] at h
  refine h.trans_eq ?_
  unfold Scales.area Scales.entropy
  field_simp
  ring

/-- The bath may change with the step size, including its temperature. -/
theorem heat_law (hg : 0 < G) (hh : 0 < ℏ)
    (steps : ∀ M (p : Transfer M), R.available M p → ∀ m ∈ Set.Ioo 0 M,
      ∀ᶠ h in 𝓝[>] (0:ℝ), Step G ℏ m (m+h) (p.entropy (m+h) - p.entropy m)) :
    HeatLaw R G ℏ := by
  intro M p hp m hm
  have h := (p.smooth m hm).hasDerivAt.tendsto_slope_zero_right
  have d := (reference_deriv G ℏ m).tendsto_slope_zero_right
  have hd : deriv p.entropy m ≤ 8 * π * G * m / ℏ := by
    refine le_of_tendsto_of_tendsto h d ?_
    filter_upwards [steps M p hp m hm, self_mem_nhdsWithin] with r hr hr0
    exact mul_le_mul_of_nonneg_left (step hg hh hr) (inv_nonneg.mpr (le_of_lt hr0))
  rw [← reference_cost (M := M) hg hh hm.1]
  unfold Transfer.cost
  change _ ≤ hawking G ℏ m * deriv (Scales.entropy G ℏ 1 1) m
  rw [(reference_deriv G ℏ m).deriv]
  exact mul_le_mul_of_nonneg_left hd (hawking_pos hg hh hm.1).le

theorem register_law (hg : 0 < G) (hh : 0 < ℏ) (n : ℕ) (hn : 1 ≤ n) :
    HeatLaw (register G ℏ n hn) G ℏ := by
  intro M p hp m hm
  change p = reference G ℏ M at hp
  rw [hp, reference_cost hg hh hm.1]

/-- Allowing every reversible reference curve moves the whole count problem
into the area requirement. This equivalence only concerns that register. -/
theorem capture_iff (hg : 0 < G) (hh : 0 < ℏ) (n : ℕ) (hn : 1 ≤ n) :
    Capturable (register G ℏ n hn) G A ↔ (n : ℝ) ≤ exp (A / (4 * (G * ℏ))) := by
  constructor
  · intro h
    exact count_from_capture hg hh h (register_law hg hh n hn) n (show n ≤ n from le_rfl)
  · intro h
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨m,hm,ha⟩ := mass_for_entropy hg hh (log_nonneg hn')
    have bound := (log_le_iff_le_exp (by linarith : (0 : ℝ) < n)).mpr h
    rw [← ha] at bound
    intro w hw hw'
    refine ⟨m,reference G ℏ m,rfl,hm,(div_le_div_iff_of_pos_right
      (show 0 < 4 * (G * ℏ) by positivity)).mp bound,?_⟩
    rw [record_entropy hw', reference_net hg hh, ha]
    exact log_le_log (by exact_mod_cast hw') (by exact_mod_cast (show w ≤ n from hw))

/-- Even the same one-bit experiment can pass at one area and fail at another. -/
theorem one_bit {G ℏ : ℝ} (hg : 0 < G) (hh : 0 < ℏ) :
    let r := register G ℏ 2 (by decide)
    HeatLaw r G ℏ ∧ (∃ A, 0 < A ∧ Admissible r G ℏ A) ∧ ¬ Admissible r G ℏ (G * ℏ) := by
  intro r
  obtain ⟨A,hA,hs⟩ := sheet_route_nonvacuous hg hh 2 (by decide)
  refine ⟨?_, ⟨A,hA,Or.inl hs⟩, ?_⟩
  · intro M p hp m hm
    change p = reference G ℏ M at hp
    rw [hp, reference_cost hg hh hm.1]
  · intro ha
    have b := readable_bits hg hh ha (b := 1) (show (2:ℕ)^1 ≤ 2 by decide)
    have eq : G * ℏ / (4 * (G * ℏ)) = 1 / 4 := by field_simp
    rw [eq, Nat.cast_one, one_mul] at b
    linarith [Real.log_two_gt_d9]

end
end FromAxioms.CaptureBudget
