import math.WardSeries
import math.LeptonTrace

set_option autoImplicit false

/-!
# Mass shells and the Ward–Takahashi hypotheses

The batches of `WardSeries` are Lebesgue integrable regulated integrands at real momenta.
With the metric of signature (-,+,+,+) a free propagator has real poles on its mass shell.
This file shows that the hypotheses of `dressed` hold for nonzero integrands and records
what they demand of a regulator. No removal of the cutoff is considered.

* Open line. Give the photon a mass and cut the loop momentum off to a small cube (a closed
  ball of the sup norm) around zero, on which the internal lines stay off their shells
  (`cutoffBatch`). The one-loop self-energy and vertex of Feynman gauge then form a batch.
  The imaginary part of the trace of the self-energy is `16 m` times the integral of a
  function of fixed sign. So for every mass `m ≠ 0` and all regular external momenta,
  `dressed` holds for an expansion whose first-order terms are the one-loop terms near zero
  loop momentum and whose first-order self-energy is not zero. If `p` and `p + q` lie on
  opposite sides of the shell, the contracted first-order vertex is not zero either
  (`dressed_nonvacuous`, `dressed_first_order`). The graphs of order two and higher are
  empty.
* Closed loops. The terms of a closed loop repeat under a shift of the loop momenta that
  adds `q` to the routed momentum. For `q ≠ 0`, a closed loop whose terms vanish almost
  everywhere outside a bounded set has zero vertex correction (`correction_zero_of_bounded`).
  For `m ≠ 0`, a formal example with a nonzero correction is a traced electron loop with one
  scalar vertex (link matrix `1`), not connected to the open line, cut off to a row of small
  cubes along a spacelike `q`. The row repeats with period `q`, which makes the loop closed.
  The integrands decay at least like the inverse square of the distance along the row,
  which makes them integrable. If the row lies on one side of a hyperplane containing `q`,
  the vertex correction is not zero (`loop_correction_ne`, `closed_nonvacuous`). For the
  row centered at the origin it is zero (`loop_correction_centered`, `closed_centered`).
  This loop is not a QED subgraph, and its cutoff depends on `q`. It can be added to the
  first-order graph (`dressed_with_loop`).
* Mass shells. If a batch consists of a single electron line of mass `m ≠ 0` with a
  continuous weight, the weight vanishes at every point of the mass shell of the line
  (`weight_vanishes_on_shell`). So a continuous weight without zeros, such as a Gaussian,
  gives no such batch (`no_damped_batch`). The weight need not vanish near the shell. For
  unit mass, a line whose weight has the squared denominators as a factor, cut off to a ball
  that meets the shell, is a batch whose integrand is not zero at points arbitrarily close
  to the shell (`near_shell`).
-/
namespace Theory.WardTakahashi.Shell
noncomputable section
open Theory.QEDScattering
open Theory.Soft (slash dot gam)
open MeasureTheory
open scoped Matrix.Norms.Elementwise
local instance : ContinuousENorm SpinMatrix := SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-! ## Cutting the terms off outside a compact set -/

section Cut
variable {K : Type} {q : Four}

open Classical in
/-- The terms on `B`, and no terms elsewhere. -/
def cut (B : Set K) (terms : K → List Term) (x : K) : List Term :=
  if x ∈ B then terms x else []

theorem value_cut (B : Set K) (terms : K → List Term) (r : K → Four) (x : K) :
    value (cut B terms x) (r x) = B.indicator (fun y => value (terms y) (r y)) x := by
  by_cases hx : x ∈ B
  · simp [cut, hx]
  · simp [cut, hx, value]

theorem radiation_cut (B : Set K) (terms : K → List Term) (r : K → Four) (x : K) (i : Fin 4) :
    radiation (cut B terms x) (r x) q i =
      B.indicator (fun y => radiation (terms y) (r y) q i) x := by
  by_cases hx : x ∈ B
  · simp [cut, hx]
  · simp [cut, hx, radiation]

theorem value_cut_const (B : Set K) (terms : K → List Term) (p : Four) (x : K) :
    value (cut B terms x) p = B.indicator (fun y => value (terms y) p) x :=
  value_cut B terms (fun _ => p) x

/-- At each point the cut-off terms are none or the original terms. -/
theorem cut_cases (B : Set K) (terms : K → List Term) (x : K) :
    cut B terms x = [] ∨ cut B terms x = terms x := by
  unfold cut
  split_ifs <;> simp

end Cut

section Cutoff
variable {K : Type} [MeasurableSpace K] [TopologicalSpace K] [OpensMeasurableSpace K]
  [T2Space K] {μ : Measure K} [IsFiniteMeasureOnCompacts μ] {q : Four}

/-- A cutoff to a compact set gives a batch if every internal line is off its mass shell
on the set and the three integrands are continuous there. -/
def cutoffBatch (B : Set K) (hB : IsCompact B) (terms : K → List Term) (r : K → Four)
    (safe : ∀ x ∈ B, away (terms x) (r x) ∧ away (terms x) (r x + q))
    (before : ContinuousOn (fun x => value (terms x) (r x)) B)
    (after : ContinuousOn (fun x => value (terms x) (r x + q)) B)
    (inserted : ∀ i, ContinuousOn (fun x => radiation (terms x) (r x) q i) B) :
    Batch μ q where
  terms := cut B terms
  r := r
  safe := Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ B
    · simpa [cut, hx] using safe x hx
    · simp [cut, hx, away]
  before :=
    ((integrable_indicator_iff hB.measurableSet).2 (before.integrableOn_compact hB)).congr
      (Filter.Eventually.of_forall fun x => (value_cut B terms r x).symm)
  after :=
    ((integrable_indicator_iff hB.measurableSet).2 (after.integrableOn_compact hB)).congr
      (Filter.Eventually.of_forall fun x => (value_cut B terms (fun x => r x + q) x).symm)
  inserted i :=
    ((integrable_indicator_iff hB.measurableSet).2 ((inserted i).integrableOn_compact hB)).congr
      (Filter.Eventually.of_forall fun x => (radiation_cut B terms r x i).symm)

/-- No terms at all. -/
def emptyBatch (r : K → Four) : Batch μ q :=
  cutoffBatch ∅ isCompact_empty (fun _ => []) r (fun _ h => by simp at h)
    (continuousOn_empty _) (continuousOn_empty _) fun _ => continuousOn_empty _

end Cutoff

/-! ## The one-loop graph of Feynman gauge -/

/-- The photon propagator of Feynman gauge with mass `M`, between two equal indices. -/
def photonWeight (M : ℝ) (k : Four) (a : Fin 4) : ℝ :=
  Forces.eta a a * (dot k k + M ^ 2)⁻¹

/-- The one-loop self-energy as four terms, one for each index of the photon. The photon
carries `k` and the internal electron carries the routed momentum minus `k`. -/
def oneLoopTerms (m M : ℝ) (k : Four) : List Term :=
  List.ofFn fun a : Fin 4 => ⟨m, [(gam a, -k)], photonWeight M k a • ends 1 (gam a)⟩

theorem value_oneLoop (m M : ℝ) (k r : Four) :
    value (oneLoopTerms m M k) r =
      ∑ a, photonWeight M k a • (gam a * electron m (r + -k) * gam a) := by
  simp [value, oneLoopTerms, chain, ends, Fin.sum_univ_four, add_assoc]

theorem radiation_oneLoop (m M : ℝ) (k r q : Four) (i : Fin 4) :
    radiation (oneLoopTerms m M k) r q i =
      ∑ a, photonWeight M k a •
        (gam a * (electron m (r + q + -k) * gam i * electron m (r + -k)) * gam a) := by
  simp [radiation, oneLoopTerms, attach, chain, ends, Fin.sum_univ_four, add_assoc]

theorem away_oneLoop {m M : ℝ} {k r : Four} (h : dot (r + -k) (r + -k) + m ^ 2 ≠ 0) :
    away (oneLoopTerms m M k) r := by
  intro t ht
  simp only [oneLoopTerms, List.mem_ofFn] at ht
  obtain ⟨a, rfl⟩ := ht
  intro l hl
  simp only [List.mem_singleton] at hl
  subst hl
  exact h

/-! ### Continuity off the shells -/

theorem continuous_shell (m : ℝ) : Continuous fun k : Four => dot k k + m ^ 2 := by
  simp only [QED.dot_expand]
  fun_prop

theorem continuousOn_electron (m : ℝ) :
    ContinuousOn (electron m) {k | dot k k + m ^ 2 ≠ 0} := by
  have hs : Continuous fun k : Four =>
      slash gam k + (Complex.I * (m : ℂ)) • (1 : SpinMatrix) := by
    simp only [Soft.slash]
    fun_prop
  exact ((continuous_shell m).continuousOn.inv₀ fun k hk => hk).smul hs.continuousOn

section OneLoop
variable {B : Set (Loops 1)}

theorem continuousOn_line {m : ℝ} {r : Four}
    (h : ∀ x ∈ B, dot (r + -x 0) (r + -x 0) + m ^ 2 ≠ 0) :
    ContinuousOn (fun x : Loops 1 => electron m (r + -x 0)) B :=
  (continuousOn_electron m).comp (continuous_const.add (continuous_apply 0).neg).continuousOn h

theorem continuousOn_photon {M : ℝ} (h : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) (a : Fin 4) :
    ContinuousOn (fun x : Loops 1 => photonWeight M (x 0) a) B :=
  continuousOn_const.mul (((continuous_shell M).comp (continuous_apply 0)).continuousOn.inv₀ h)

theorem continuousOn_value {m M : ℝ} {r : Four}
    (h : ∀ x ∈ B, dot (r + -x 0) (r + -x 0) + m ^ 2 ≠ 0)
    (hM : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) :
    ContinuousOn (fun x : Loops 1 => value (oneLoopTerms m M (x 0)) r) B := by
  simp only [value_oneLoop]
  exact continuousOn_finsetSum _ fun a _ =>
    (continuousOn_photon hM a).smul
      ((continuousOn_const.mul (continuousOn_line h)).mul continuousOn_const)

theorem continuousOn_radiation {m M : ℝ} {r q : Four}
    (h : ∀ x ∈ B, dot (r + -x 0) (r + -x 0) + m ^ 2 ≠ 0)
    (h' : ∀ x ∈ B, dot (r + q + -x 0) (r + q + -x 0) + m ^ 2 ≠ 0)
    (hM : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) (i : Fin 4) :
    ContinuousOn (fun x : Loops 1 => radiation (oneLoopTerms m M (x 0)) r q i) B := by
  simp only [radiation_oneLoop]
  exact continuousOn_finsetSum _ fun a _ =>
    (continuousOn_photon hM a).smul
      ((continuousOn_const.mul
        (((continuousOn_line h').mul continuousOn_const).mul (continuousOn_line h))).mul
        continuousOn_const)

/-! ### The batch, the graph and the expansion -/

variable {m M : ℝ} {p q : Four}

/-- The one-loop self-energy and vertex with the loop momentum `x 0` cut off outside a
compact set `B`, on which the two electron lines and the photon are off their shells. -/
def oneLoopBatch (hB : IsCompact B) (hp : ∀ x ∈ B, dot (p + -x 0) (p + -x 0) + m ^ 2 ≠ 0)
    (hpq : ∀ x ∈ B, dot (p + q + -x 0) (p + q + -x 0) + m ^ 2 ≠ 0)
    (hM : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) : Batch (volume : Measure (Loops 1)) q :=
  cutoffBatch B hB (fun x => oneLoopTerms m M (x 0)) (fun _ => p)
    (fun x hx => ⟨away_oneLoop (hp x hx), away_oneLoop (hpq x hx)⟩)
    (continuousOn_value hp hM) (continuousOn_value hpq hM) (continuousOn_radiation hp hpq hM)

/-- The one-loop graph. The electron line carries `p` and there is no closed line. -/
def oneLoopGraph (hB : IsCompact B) (hp : ∀ x ∈ B, dot (p + -x 0) (p + -x 0) + m ^ 2 ≠ 0)
    (hpq : ∀ x ∈ B, dot (p + q + -x 0) (p + q + -x 0) + m ^ 2 ≠ 0)
    (hM : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) : Graphs 1 p q where
  line := oneLoopBatch hB hp hpq hM
  momentum _ := rfl
  cycles := []

/-- The one-loop graph at first order and no graphs at higher orders. -/
def oneLoopExpansion (hB : IsCompact B)
    (hp : ∀ x ∈ B, dot (p + -x 0) (p + -x 0) + m ^ 2 ≠ 0)
    (hpq : ∀ x ∈ B, dot (p + q + -x 0) (p + q + -x 0) + m ^ 2 ≠ 0)
    (hM : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) : Expansion p q
  | 0 => oneLoopGraph hB hp hpq hM
  | _ + 1 => ⟨emptyBatch fun _ => p, fun _ => rfl, []⟩

/-! ### The trace of the self-energy -/

/-- The trace, as a continuous real-linear map. -/
def traceCLM : SpinMatrix →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin 4) ℝ ℂ).mkContinuous 4 fun A => by
    rw [Matrix.traceLinearMap_apply, Matrix.trace]
    calc ‖∑ i, A.diag i‖ ≤ ∑ i, ‖A.diag i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, ‖A‖ :=
        Finset.sum_le_sum fun _ _ => Matrix.norm_apply_le_norm A
      _ = 4 * ‖A‖ := by simp

/-- The imaginary part of the trace. -/
def imTrace : SpinMatrix →L[ℝ] ℝ := Complex.imCLM.comp traceCLM

theorem imTrace_apply (A : SpinMatrix) : imTrace A = (Matrix.trace A).im := rfl

theorem trace_gam (μ : Fin 4) : Matrix.trace (gam μ) = 0 := by
  fin_cases μ <;> simp [Matrix.trace, Fin.sum_univ_four, gam, Soft.g0, Soft.g1, Soft.g2, Soft.g3]

theorem trace_slash (k : Four) : Matrix.trace (slash gam k) = 0 := by
  simp [Soft.slash, Matrix.trace_sum, Matrix.trace_smul, trace_gam]

theorem gam_sq (a : Fin 4) : gam a * gam a = Forces.eta a a • (1 : SpinMatrix) := by
  have h := Soft.gam_clifford a a
  rw [two_mul, add_smul] at h
  exact QED.eq_of_add_self_eq h

theorem trace_sandwich (a : Fin 4) (X : SpinMatrix) :
    Matrix.trace (gam a * X * gam a) = Forces.eta a a • Matrix.trace X := by
  rw [Matrix.trace_mul_cycle, gam_sq, Matrix.smul_mul, one_mul, Matrix.trace_smul]

theorem trace_electron (m : ℝ) (k : Four) :
    Matrix.trace (electron m k) =
      (dot k k + m ^ 2)⁻¹ • (((4 * m : ℝ) : ℂ) * Complex.I) := by
  rw [electron, Matrix.trace_smul, Matrix.trace_add, trace_slash, zero_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  congr 1
  simp only [smul_eq_mul]
  push_cast
  ring

theorem imTrace_electron (m : ℝ) (k : Four) :
    (Matrix.trace (electron m k)).im = 4 * m * (dot k k + m ^ 2)⁻¹ := by
  rw [trace_electron, Complex.smul_im, Complex.mul_I_im, Complex.ofReal_re, smul_eq_mul]
  ring

theorem trace_value (m M : ℝ) (k r : Four) :
    Matrix.trace (value (oneLoopTerms m M k) r) =
      (4 * (dot k k + M ^ 2)⁻¹) • Matrix.trace (electron m (r + -k)) := by
  rw [value_oneLoop, Matrix.trace_sum]
  simp only [Matrix.trace_smul, trace_sandwich, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [photonWeight, Fin.sum_univ_four, Forces.eta_00, Forces.eta_11, Forces.eta_22,
    Forces.eta_33]
  ring

theorem imTrace_value (m M : ℝ) (k r : Four) :
    imTrace (value (oneLoopTerms m M k) r) =
      16 * m * (dot k k + M ^ 2)⁻¹ * (dot (r + -k) (r + -k) + m ^ 2)⁻¹ := by
  rw [imTrace_apply, trace_value, Complex.smul_im, imTrace_electron, smul_eq_mul]
  ring

/-! ### The first-order self-energy -/

/-- Let `m ≠ 0` and let `B` have positive volume. On `B`, let the photon denominator be
positive and let the electron denominator at the external momentum `r` have the sign of
`s`. If the cut-off integrand at `r` is integrable, then `s m` times the imaginary part of
the trace of the self-energy at `r` is positive. -/
theorem oneLoop_imTrace_pos (hB : IsCompact B)
    (hp : ∀ x ∈ B, dot (p + -x 0) (p + -x 0) + m ^ 2 ≠ 0)
    (hpq : ∀ x ∈ B, dot (p + q + -x 0) (p + q + -x 0) + m ^ 2 ≠ 0)
    (hM : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) (hm : m ≠ 0) {r : Four}
    (hF : Integrable (fun x => value ((oneLoopGraph hB hp hpq hM).line.terms x) r) volume)
    {s : ℝ} (hsign : ∀ x ∈ B, 0 < s * (dot (r + -x 0) (r + -x 0) + m ^ 2))
    (hphoton : ∀ x ∈ B, 0 < dot (x 0) (x 0) + M ^ 2) (hvol : 0 < volume B) :
    0 < s * m * imTrace ((oneLoopGraph hB hp hpq hM).selfEnergy r) := by
  set G := oneLoopGraph hB hp hpq hM
  let g : Loops 1 → ℝ := fun x =>
    16 * m * (dot (x 0) (x 0) + M ^ 2)⁻¹ * (dot (r + -x 0) (r + -x 0) + m ^ 2)⁻¹
  have g_pos : ∀ x ∈ B, 0 < s * m * g x := by
    intro x hx
    have h1 := hsign x hx
    have h2 : 0 < s * (dot (r + -x 0) (r + -x 0) + m ^ 2)⁻¹ := by
      have h3 : dot (r + -x 0) (r + -x 0) + m ^ 2 ≠ 0 := right_ne_zero_of_mul h1.ne'
      have h4 : 0 < (dot (r + -x 0) (r + -x 0) + m ^ 2) ^ 2 := by positivity
      have h5 : s * (dot (r + -x 0) (r + -x 0) + m ^ 2)⁻¹ =
          s * (dot (r + -x 0) (r + -x 0) + m ^ 2) / (dot (r + -x 0) (r + -x 0) + m ^ 2) ^ 2 := by
        field_simp
      rw [h5]
      exact div_pos h1 h4
    have h6 : s * m * g x = 16 * m ^ 2 * (dot (x 0) (x 0) + M ^ 2)⁻¹ *
        (s * (dot (r + -x 0) (r + -x 0) + m ^ 2)⁻¹) := by
      simp only [g]
      ring
    rw [h6]
    have h7 : 0 < m ^ 2 := by positivity
    exact mul_pos (mul_pos (by positivity) (inv_pos.2 (hphoton x hx))) h2
  have heq : ∀ x, imTrace (value (G.line.terms x) r) = B.indicator g x := by
    intro x
    change imTrace (value (cut B (fun x => oneLoopTerms m M (x 0)) x) r) = _
    rw [value_cut_const]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, imTrace_value]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]
  have hint : Integrable (B.indicator g) volume :=
    (imTrace.integrable_comp hF).congr (Filter.Eventually.of_forall heq)
  have hnn : 0 ≤ fun x => s * m * B.indicator g x := fun x => by
    show 0 ≤ s * m * B.indicator g x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; exact (g_pos x hx).le
    · rw [Set.indicator_of_notMem hx, mul_zero]
  have hpos : 0 < ∫ x, s * m * B.indicator g x := by
    rw [integral_pos_iff_support_of_nonneg hnn (hint.const_mul (s * m))]
    refine lt_of_lt_of_le hvol (measure_mono fun x hx => ?_)
    rw [Function.mem_support, Set.indicator_of_mem hx]
    exact (g_pos x hx).ne'
  have key : ∫ x, B.indicator g x = imTrace (G.selfEnergy r) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x => (heq x).symm)).trans
      (imTrace.integral_comp_comm hF)
  rw [integral_const_mul, key] at hpos
  exact hpos

/-- **The first-order self-energy is not zero.** Let `m ≠ 0` and let `B` have positive
volume. If the photon denominator is positive on `B` and the electron denominator at `p`
has a fixed sign `s` there, then the one-loop self-energy at `p` is not zero. -/
theorem oneLoop_selfEnergy_ne (hB : IsCompact B)
    (hp : ∀ x ∈ B, dot (p + -x 0) (p + -x 0) + m ^ 2 ≠ 0)
    (hpq : ∀ x ∈ B, dot (p + q + -x 0) (p + q + -x 0) + m ^ 2 ≠ 0)
    (hM : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) (hm : m ≠ 0) {s : ℝ}
    (hsign : ∀ x ∈ B, 0 < s * (dot (p + -x 0) (p + -x 0) + m ^ 2))
    (hphoton : ∀ x ∈ B, 0 < dot (x 0) (x 0) + M ^ 2) (hvol : 0 < volume B) :
    (oneLoopGraph hB hp hpq hM).selfEnergy p ≠ 0 := by
  intro h0
  have h := oneLoop_imTrace_pos hB hp hpq hM hm (r := p)
    (oneLoopGraph hB hp hpq hM).line.before hsign hphoton hvol
  rw [h0, map_zero, mul_zero] at h
  exact lt_irrefl 0 h

/-- **The self-energies at `p` and at `p + q` differ.** Let `m ≠ 0` and let `B` have
positive volume, with the photon denominator positive on `B`. If the electron denominators
at `p` and at `p + q` have opposite fixed signs on `B`, the one-loop self-energies at `p`
and at `p + q` differ. -/
theorem oneLoop_selfEnergy_shift_ne (hB : IsCompact B)
    (hp : ∀ x ∈ B, dot (p + -x 0) (p + -x 0) + m ^ 2 ≠ 0)
    (hpq : ∀ x ∈ B, dot (p + q + -x 0) (p + q + -x 0) + m ^ 2 ≠ 0)
    (hM : ∀ x ∈ B, dot (x 0) (x 0) + M ^ 2 ≠ 0) (hm : m ≠ 0) {s s' : ℝ} (hs : s * s' < 0)
    (hsign : ∀ x ∈ B, 0 < s * (dot (p + -x 0) (p + -x 0) + m ^ 2))
    (hsign' : ∀ x ∈ B, 0 < s' * (dot (p + q + -x 0) (p + q + -x 0) + m ^ 2))
    (hphoton : ∀ x ∈ B, 0 < dot (x 0) (x 0) + M ^ 2) (hvol : 0 < volume B) :
    (oneLoopGraph hB hp hpq hM).selfEnergy p ≠
      (oneLoopGraph hB hp hpq hM).selfEnergy (p + q) := by
  intro h0
  have h1 := oneLoop_imTrace_pos hB hp hpq hM hm (r := p)
    (oneLoopGraph hB hp hpq hM).line.before hsign hphoton hvol
  have h2 := oneLoop_imTrace_pos hB hp hpq hM hm (r := p + q)
    (oneLoopGraph hB hp hpq hM).line.after hsign' hphoton hvol
  rw [← h0] at h2
  set a := imTrace ((oneLoopGraph hB hp hpq hM).selfEnergy p)
  have h3 : 0 < (s * s') * (m * a) ^ 2 := by
    calc 0 < s * m * a * (s' * m * a) := mul_pos h1 h2
      _ = (s * s') * (m * a) ^ 2 := by ring
  nlinarith [sq_nonneg (m * a)]

open Topology in
/-- **The hypotheses of `dressed` hold with nonzero first-order terms.** Let `m ≠ 0` and let
both external momenta be off the mass shell, as `dressed` requires. Give the photon mass
one and cut the loop momentum off outside a small cube (a closed ball of the sup norm)
around zero. Then the one-loop graph of Feynman gauge is a batch, its self-energy is not
zero, and `dressed` applies. At every loop momentum the first-order terms are the one-loop
terms or none, and near zero they are the one-loop terms. If `p` and `p + q` lie on
opposite sides of the shell, the contracted first-order vertex is not zero either. The
graphs of order two and higher are empty. -/
theorem dressed_nonvacuous (hm : m ≠ 0) (h : regular m p) (h' : regular m (p + q)) :
    ∃ g : Expansion p q,
      (∀ᶠ x in 𝓝 (0 : Loops 1), (g 0).line.terms x = oneLoopTerms m 1 (x 0)) ∧
      (∀ x, (g 0).line.terms x = [] ∨ (g 0).line.terms x = oneLoopTerms m 1 (x 0)) ∧
      (g 0).selfEnergy p ≠ 0 ∧
      ((dot p p + m ^ 2) * (dot (p + q) (p + q) + m ^ 2) < 0 →
        contract q (g 0).vertex ≠ 0) ∧
      contractedSeries q (fun j => (g j).vertex) =
        (↑(propagator h' fun j => (g j).selfEnergy (p + q))⁻¹ : PowerSeries SpinMatrix) -
          ↑(propagator h fun j => (g j).selfEnergy p)⁻¹ := by
  have c1 : Continuous fun x : Loops 1 =>
      (dot p p + m ^ 2) * (dot (p + -x 0) (p + -x 0) + m ^ 2) :=
    continuous_const.mul ((continuous_shell m).comp (continuous_const.add (continuous_apply 0).neg))
  have c2 : Continuous fun x : Loops 1 =>
      (dot (p + q) (p + q) + m ^ 2) * (dot (p + q + -x 0) (p + q + -x 0) + m ^ 2) :=
    continuous_const.mul ((continuous_shell m).comp (continuous_const.add (continuous_apply 0).neg))
  have c3 : Continuous fun x : Loops 1 => dot (x 0) (x 0) + 1 ^ 2 :=
    (continuous_shell 1).comp (continuous_apply 0)
  have e1 : ∀ᶠ x in 𝓝 (0 : Loops 1),
      0 < (dot p p + m ^ 2) * (dot (p + -x 0) (p + -x 0) + m ^ 2) := by
    refine Filter.Tendsto.eventually_const_lt ?_ (c1.tendsto 0)
    have hz : p + -(0 : Loops 1) 0 = p := by simp
    rw [hz]
    exact mul_self_pos.2 h
  have e2 : ∀ᶠ x in 𝓝 (0 : Loops 1),
      0 < (dot (p + q) (p + q) + m ^ 2) * (dot (p + q + -x 0) (p + q + -x 0) + m ^ 2) := by
    refine Filter.Tendsto.eventually_const_lt ?_ (c2.tendsto 0)
    have hz : p + q + -(0 : Loops 1) 0 = p + q := by simp
    rw [hz]
    exact mul_self_pos.2 h'
  have e3 : ∀ᶠ x in 𝓝 (0 : Loops 1), 0 < dot (x 0) (x 0) + 1 ^ 2 := by
    refine Filter.Tendsto.eventually_const_lt ?_ (c3.tendsto 0)
    simp [QED.dot_expand]
  obtain ⟨r, hr, ok⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e1.and (e2.and e3))
  have hB := isCompact_closedBall (0 : Loops 1) r
  have hp : ∀ x ∈ Metric.closedBall (0 : Loops 1) r,
      dot (p + -x 0) (p + -x 0) + m ^ 2 ≠ 0 := fun x hx =>
    right_ne_zero_of_mul (ok hx).1.ne'
  have hpq : ∀ x ∈ Metric.closedBall (0 : Loops 1) r,
      dot (p + q + -x 0) (p + q + -x 0) + m ^ 2 ≠ 0 := fun x hx =>
    right_ne_zero_of_mul (ok hx).2.1.ne'
  have hM : ∀ x ∈ Metric.closedBall (0 : Loops 1) r, dot (x 0) (x 0) + 1 ^ 2 ≠ 0 :=
    fun x hx => (ok hx).2.2.ne'
  have hvol := Metric.measure_closedBall_pos volume (0 : Loops 1) hr
  refine ⟨oneLoopExpansion hB hp hpq hM, ?_, fun x => ?_,
    oneLoop_selfEnergy_ne hB hp hpq hM hm (fun x hx => (ok hx).1) (fun x hx => (ok hx).2.2) hvol,
    fun hopp => ?_, dressed h h' _⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0 : Loops 1) hr] with x hx
    show cut (Metric.closedBall (0 : Loops 1) r) (fun x => oneLoopTerms m 1 (x 0)) x = _
    simp [cut, hx]
  · exact cut_cases (Metric.closedBall (0 : Loops 1) r) (fun x => oneLoopTerms m 1 (x 0)) x
  · rw [order]
    exact sub_ne_zero.2 (oneLoop_selfEnergy_shift_ne hB hp hpq hM hm hopp
      (fun x hx => (ok hx).1) (fun x hx => (ok hx).2.1) (fun x hx => (ok hx).2.2) hvol)

end OneLoop

/-- For `m ≠ 0` the momenta `0` and `(2 m, 0, 0, 0)` lie on opposite sides of the mass
shell. -/
theorem opposite_sides {m : ℝ} (hm : m ≠ 0) :
    (dot (0 : Four) 0 + m ^ 2) *
      (dot ((0 : Four) + Pi.single 0 (2 * m)) ((0 : Four) + Pi.single 0 (2 * m)) + m ^ 2) < 0 := by
  have e0 : (Pi.single 0 (2 * m) : Four) 0 = 2 * m := by simp
  have e1 : (Pi.single 0 (2 * m) : Four) 1 = 0 := by simp
  have e2 : (Pi.single 0 (2 * m) : Four) 2 = 0 := by simp
  have e3 : (Pi.single 0 (2 * m) : Four) 3 = 0 := by simp
  rw [zero_add, QED.dot_expand, QED.dot_expand, e0, e1, e2, e3]
  simp only [Pi.zero_apply]
  have h2 : 0 < m ^ 2 := by positivity
  nlinarith [mul_pos h2 h2]

open Topology in
/-- **A first-order identity between nonzero matrices.** For every mass `m ≠ 0` take
`p = 0` and `q = (2 m, 0, 0, 0)`. Both momenta are regular and lie on opposite sides of the
shell. The expansion of `dressed_nonvacuous` satisfies `dressed`, and its contracted
first-order vertex is not zero. -/
theorem dressed_first_order {m : ℝ} (hm : m ≠ 0) :
    ∃ (p q : Four) (h : regular m p) (h' : regular m (p + q)) (g : Expansion p q),
      p = 0 ∧ q = Pi.single 0 (2 * m) ∧
      (∀ᶠ x in 𝓝 (0 : Loops 1), (g 0).line.terms x = oneLoopTerms m 1 (x 0)) ∧
      (∀ x, (g 0).line.terms x = [] ∨ (g 0).line.terms x = oneLoopTerms m 1 (x 0)) ∧
      contract q (g 0).vertex ≠ 0 ∧
      contractedSeries q (fun j => (g j).vertex) =
        (↑(propagator h' fun j => (g j).selfEnergy (p + q))⁻¹ : PowerSeries SpinMatrix) -
          ↑(propagator h fun j => (g j).selfEnergy p)⁻¹ := by
  have hopp := opposite_sides hm
  have h : regular m (0 : Four) := left_ne_zero_of_mul hopp.ne
  have h' : regular m ((0 : Four) + Pi.single 0 (2 * m)) := right_ne_zero_of_mul hopp.ne
  obtain ⟨g, hnear, hform, -, hv, hd⟩ := dressed_nonvacuous hm h h'
  exact ⟨0, Pi.single 0 (2 * m), h, h', g, rfl, rfl, hnear, hform, hv hopp, hd⟩

/-! ## A formal closed loop -/

/-- A closed electron loop with one scalar vertex: the link matrix is `1` and the line is
traced. It is not connected to the open line. -/
def tadpole (m : ℝ) : Term := ⟨m, [(1, 0)], traced 1⟩

theorem value_tadpole (m : ℝ) (k : Four) :
    value [tadpole m] k = Matrix.trace (electron m k) • (1 : SpinMatrix) := by
  simp [value, tadpole, chain, traced]

theorem radiation_tadpole (m : ℝ) (k q : Four) (i : Fin 4) :
    radiation [tadpole m] k q i =
      Matrix.trace (electron m (k + q) * gam i * electron m k) • (1 : SpinMatrix) := by
  simp [radiation, tadpole, attach, chain, traced]

theorem away_tadpole {m : ℝ} {k : Four} (h : dot k k + m ^ 2 ≠ 0) : away [tadpole m] k := by
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  intro l hl
  simp only [tadpole, List.mem_singleton] at hl
  subst hl
  simpa [regular, tadpole] using h

/-! ### Traces of the loop -/

theorem dot_comm' (a b : Four) : dot a b = dot b a := by
  simp only [QED.dot_expand]
  ring

theorem trace_slash_two (a b : Four) :
    Matrix.trace (slash gam a * slash gam b) = ((4 * dot a b : ℝ) : ℂ) := by
  have h := congrArg Matrix.trace (Soft.slash_anticomm gam Soft.gam_clifford a b)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (slash gam b), Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin] at h
  have h2 : (2 : ℂ) * Matrix.trace (slash gam a * slash gam b) =
      2 * ((4 * dot a b : ℝ) : ℂ) := by
    rw [two_mul, h, Complex.real_smul]
    push_cast
    ring
  exact mul_left_cancel₀ two_ne_zero h2

theorem trace_slash_three (a b c : Four) :
    Matrix.trace (slash gam a * slash gam b * slash gam c) = 0 := by
  have h := Theory.LeptonScattering.trace_three a b c
  simpa [Theory.FormFactor.G, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.I_ne_zero] using h

theorem trace_electron' (m : ℝ) (k : Four) :
    Matrix.trace (electron m k) = ((4 * m * (dot k k + m ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I := by
  rw [trace_electron, Complex.real_smul]
  push_cast
  ring

/-- The trace of a vertex between two electron propagators. -/
theorem trace_vertex (m : ℝ) (a b : Four) (i : Fin 4) :
    Matrix.trace (electron m a * gam i * electron m b) =
      ((4 * m * dot (a + b) (Pi.single i 1) *
        ((dot a a + m ^ 2)⁻¹ * (dot b b + m ^ 2)⁻¹) : ℝ) : ℂ) * Complex.I := by
  rw [← QED.slash_single gam i]
  set e : Four := Pi.single i 1
  simp only [electron, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
    smul_add, Matrix.trace_add, Matrix.trace_smul, trace_slash_three, trace_slash_two,
    trace_slash]
  rw [dot_comm' e b]
  have hd : dot (a + b) e = dot a e + dot b e := by
    simp only [QED.dot_expand, Pi.add_apply]
    ring
  rw [hd]
  simp only [Complex.real_smul, smul_eq_mul, smul_zero, zero_add, add_zero, mul_zero]
  push_cast
  ring

theorem value_tadpole' (m : ℝ) (k : Four) :
    value [tadpole m] k =
      (((4 * m * (dot k k + m ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) • (1 : SpinMatrix) := by
  rw [value_tadpole, trace_electron']

theorem radiation_tadpole' (m : ℝ) (k q : Four) (i : Fin 4) :
    radiation [tadpole m] k q i =
      (((4 * m * dot (k + q + k) (Pi.single i 1) *
        ((dot (k + q) (k + q) + m ^ 2)⁻¹ * (dot k k + m ^ 2)⁻¹) : ℝ) : ℂ) * Complex.I) •
        (1 : SpinMatrix) := by
  rw [radiation_tadpole, trace_vertex]

/-- The map `k ↦ -k - q` reverses the sign of the inserted terms of the loop. -/
theorem radiation_tadpole_reflect (m : ℝ) (a q : Four) (i : Fin 4) :
    radiation [tadpole m] (-q - a) q i = -radiation [tadpole m] a q i := by
  rw [radiation_tadpole', radiation_tadpole']
  have h1 : -q - a + q + (-q - a) = -(a + q + a) := by abel
  have h2 : -q - a + q = -a := by abel
  have h3 : dot (-a) (-a) = dot a a := by
    simp only [QED.dot_expand, Pi.neg_apply]
    ring
  have h4 : dot (-q - a) (-q - a) = dot (a + q) (a + q) := by
    simp only [QED.dot_expand, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  have h5 : dot (-(a + q + a)) (Pi.single i 1) = -dot (a + q + a) (Pi.single i 1) := by
    simp only [QED.dot_expand, Pi.neg_apply]
    ring
  rw [h1, h2, h3, h4, h5, ← neg_smul]
  congr 1
  push_cast
  ring

theorem norm_one_le : ‖(1 : SpinMatrix)‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).2 fun i j => by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem norm_imag_smul_one (ρ : ℝ) :
    ‖((ρ : ℂ) * Complex.I) • (1 : SpinMatrix)‖ ≤ |ρ| := by
  calc ‖((ρ : ℂ) * Complex.I) • (1 : SpinMatrix)‖
      ≤ ‖(ρ : ℂ) * Complex.I‖ * ‖(1 : SpinMatrix)‖ := norm_smul_le _ _
    _ ≤ ‖(ρ : ℂ) * Complex.I‖ * 1 := by gcongr; exact norm_one_le
    _ = |ρ| := by simp

theorem imTrace_imag_smul_one (ρ : ℝ) :
    imTrace (((ρ : ℂ) * Complex.I) • (1 : SpinMatrix)) = 4 * ρ := by
  rw [imTrace_apply, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have h : (ρ : ℂ) * Complex.I * ((4 : ℕ) : ℂ) = ((4 * ρ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.mul_I_im, Complex.ofReal_re]

theorem abs_dot_single_le (v : Four) (i : Fin 4) : |dot v (Pi.single i 1)| ≤ ‖v‖ := by
  have h : |dot v (Pi.single i 1)| = ‖v i‖ := by
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [QED.dot_expand]
  rw [h]
  exact norm_le_pi_norm v i

/-! ### A row of cubes along `q` -/

/-- The center of the `j`-th cube. -/
def center (c q : Four) (j : ℤ) : Loops 1 := fun _ => c + (j : ℝ) • q

/-- The closed balls of the sup norm (cubes) of radius `δ` around `c + j q` for all
integers `j`. -/
def cells (c : Four) (δ : ℝ) (q : Four) : Set (Loops 1) :=
  ⋃ j : ℤ, Metric.closedBall (center c q j) δ

theorem center_succ (c q : Four) (j : ℤ) :
    center c q j + (fun _ => q) = center c q (j + 1) := by
  funext l
  simp only [center, Pi.add_apply, Int.cast_add, Int.cast_one, add_smul, one_smul]
  abel

theorem mem_cells_shift {c q : Four} {δ : ℝ} (x : Loops 1) :
    x + (fun _ => q) ∈ cells c δ q ↔ x ∈ cells c δ q := by
  simp only [cells, Set.mem_iUnion, Metric.mem_closedBall]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j - 1, ?_⟩
    rwa [← dist_add_right x (center c q (j - 1)) (fun _ => q), center_succ, sub_add_cancel]
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, by rwa [← center_succ, dist_add_right]⟩

/-- For the row centered at the origin, `x ↦ -x - q` maps the row to itself. -/
theorem mem_cells_reflect {q : Four} {δ : ℝ} (x : Loops 1) :
    -(fun _ => q) - x ∈ cells 0 δ q ↔ x ∈ cells 0 δ q := by
  have key : ∀ (y : Loops 1) (j : ℤ),
      dist (-(fun _ => q) - y) (center 0 q j) = dist y (center 0 q (-j - 1)) := by
    intro y j
    rw [dist_eq_norm, dist_eq_norm]
    have e : -(fun _ => q) - y - center 0 q j = -(y - center 0 q (-j - 1)) := by
      funext l
      simp only [center, Pi.sub_apply, Pi.neg_apply, Int.cast_sub, Int.cast_neg, Int.cast_one,
        zero_add, sub_smul, neg_smul, one_smul]
      abel
    rw [e, norm_neg]
  simp only [cells, Set.mem_iUnion, Metric.mem_closedBall]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨-j - 1, by rwa [← key]⟩
  · rintro ⟨j, hj⟩
    refine ⟨-j - 1, ?_⟩
    rw [key, show -(-j - 1) - 1 = j by ring]
    exact hj

theorem cell_decomp {c q : Four} {δ : ℝ} {j : ℤ} {x : Loops 1}
    (hx : x ∈ Metric.closedBall (center c q j) δ) :
    x 0 - (j : ℝ) • q ∈ Metric.closedBall c δ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  have h : x 0 - (j : ℝ) • q - c = (x - center c q j) 0 := by
    simp only [center, Pi.sub_apply]
    abel
  rw [h]
  exact (norm_le_pi_norm (x - center c q j) 0).trans hx

/-- A summable bound on the cubes gives an integrable function on their union. -/
theorem integrable_cells {E : Type*} [NormedAddCommGroup E] {F : Loops 1 → E} {c q : Four}
    {δ C : ℝ} (hF : ∀ j : ℤ, ContinuousOn F (Metric.closedBall (center c q j) δ))
    (hb : ∀ j : ℤ, ∀ x ∈ Metric.closedBall (center c q j) δ,
      ‖F x‖ ≤ C * (1 + (j : ℝ) ^ 2)⁻¹) :
    Integrable ((cells c δ q).indicator F) := by
  refine (integrable_indicator_iff (MeasurableSet.iUnion fun j => measurableSet_closedBall)).2 ?_
  show IntegrableOn F (⋃ j : ℤ, Metric.closedBall (center c q j) δ)
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun j => (hF j).integrableOn_compact (isCompact_closedBall _ _)) ?_
  have h0 : Summable fun j : ℤ => 1 / (j : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have h1 : Summable fun j : ℤ => (1 + (j : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually h0 ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with j hj
    have hj' : (0 : ℝ) < (j : ℝ) ^ 2 := by
      have : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
      positivity
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ hj' (by linarith)
  set V := volume.real (Metric.closedBall (0 : Loops 1) δ)
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _)
    (fun j => ?_) (h1.mul_left (C * V))
  have hV : volume.real (Metric.closedBall (center c q j) δ) = V := by
    simp only [V, measureReal_def, Measure.addHaar_closedBall_center]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => ‖F x‖)
    (s := Metric.closedBall (center c q j) δ) measure_closedBall_lt_top
    (fun x hx => by rw [norm_norm]; exact hb j x hx)
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _), hV] at h2
  calc ∫ x in Metric.closedBall (center c q j) δ, ‖F x‖
      ≤ C * (1 + (j : ℝ) ^ 2)⁻¹ * V := h2
    _ = C * V * (1 + (j : ℝ) ^ 2)⁻¹ := by ring

/-! ### Lower bounds along the row -/

/-- For spacelike `q`, the condition on `u` under which the denominator at `t q + u` is at
least `kappa m q * (1 + t ^ 2)` for every real `t` (`tube_lower`). -/
def good (m : ℝ) (q u : Four) : Prop :=
  dot q q * m ^ 2 / 2 < dot q q * (dot u u + m ^ 2) - 2 * dot q u ^ 2

/-- The constant of the quadratic lower bound. -/
def kappa (m : ℝ) (q : Four) : ℝ := min (dot q q) (m ^ 2) / 2

theorem kappa_pos {m : ℝ} {q : Four} (hm : m ≠ 0) (hq : 0 < dot q q) : 0 < kappa m q :=
  half_pos (lt_min hq (by positivity))

theorem dot_tube (q u : Four) (t : ℝ) :
    dot (t • q + u) (t • q + u) = t ^ 2 * dot q q + 2 * t * dot q u + dot u u := by
  simp only [QED.dot_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tube_lower {m : ℝ} {q u : Four} (hq : 0 < dot q q) (hu : good m q u) (t : ℝ) :
    kappa m q * (1 + t ^ 2) ≤ dot (t • q + u) (t • q + u) + m ^ 2 := by
  rw [dot_tube]
  unfold good at hu
  unfold kappa
  have h1 : dot q q * (dot q q * t ^ 2 / 2 + m ^ 2 / 2) ≤
      dot q q * (t ^ 2 * dot q q + 2 * t * dot q u + dot u u + m ^ 2) := by
    nlinarith [sq_nonneg (dot q q * t + 2 * dot q u)]
  have h2 := le_of_mul_le_mul_left h1 hq
  have h3 : min (dot q q) (m ^ 2) ≤ dot q q := min_le_left _ _
  have h4 : min (dot q q) (m ^ 2) ≤ m ^ 2 := min_le_right _ _
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg t)]

theorem tube_norm (q : Four) {u : Four} {R : ℝ} (hu : ‖u‖ ≤ R) (t : ℝ) :
    ‖t • q + u‖ ≤ (‖q‖ + R) * (1 + t ^ 2) := by
  have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1)]
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  calc ‖t • q + u‖ ≤ |t| * ‖q‖ + R := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hu)
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (1 + t ^ 2) * ‖q‖ + R * (1 + t ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg q)) ?_
        nlinarith [sq_nonneg t]
    _ = (‖q‖ + R) * (1 + t ^ 2) := by ring

theorem cell_facts {m : ℝ} {c q : Four} {δ : ℝ} (hq : 0 < dot q q)
    (hc : ∀ u ∈ Metric.closedBall c δ, good m q u) {j : ℤ} {x : Loops 1}
    (hx : x ∈ Metric.closedBall (center c q j) δ) :
    kappa m q * (1 + (j : ℝ) ^ 2) ≤ dot (x 0) (x 0) + m ^ 2 ∧
    kappa m q * (1 + ((j : ℝ) + 1) ^ 2) ≤ dot (x 0 + q) (x 0 + q) + m ^ 2 ∧
    ‖x 0‖ ≤ (‖q‖ + (‖c‖ + δ)) * (1 + (j : ℝ) ^ 2) ∧
    ‖x 0 + q‖ ≤ (‖q‖ + (‖c‖ + δ)) * (1 + ((j : ℝ) + 1) ^ 2) := by
  obtain ⟨u, hu, e1⟩ : ∃ u, u ∈ Metric.closedBall c δ ∧ x 0 = (j : ℝ) • q + u :=
    ⟨_, cell_decomp hx, by abel⟩
  have hgood := hc u hu
  have hnorm : ‖u‖ ≤ ‖c‖ + δ := norm_le_of_mem_closedBall hu
  have e2 : (j : ℝ) • q + u + q = ((j : ℝ) + 1) • q + u := by
    rw [add_smul, one_smul]
    abel
  rw [e1, e2]
  exact ⟨tube_lower hq hgood _, tube_lower hq hgood _, tube_norm q hnorm _, tube_norm q hnorm _⟩

theorem inv_le_of_lower {D κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (h : κ * s ≤ D) :
    |D⁻¹| ≤ κ⁻¹ * s⁻¹ := by
  have hD : 0 < D := (mul_pos hκ hs).trans_le h
  rw [abs_of_pos (inv_pos.2 hD), ← mul_inv]
  exact inv_anti₀ (mul_pos hκ hs) h

theorem shift_le (t : ℝ) : (1 + (t + 1) ^ 2)⁻¹ ≤ 5 * (1 + t ^ 2)⁻¹ := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have h2 : 0 < 1 + (t + 1) ^ 2 := by positivity
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ h2 h1]
  nlinarith [sq_nonneg (2 * t + 5 / 2)]

/-! ### The loop is a batch -/

section Loop
variable {m : ℝ} {c q : Four} {δ : ℝ}

theorem loop_before (hm : m ≠ 0) (hq : 0 < dot q q)
    (hc : ∀ u ∈ Metric.closedBall c δ, good m q u) :
    Integrable ((cells c δ q).indicator fun x : Loops 1 => value [tadpole m] (x 0)) := by
  have hκ := kappa_pos hm hq
  refine integrable_cells (C := |4 * m| * (kappa m q)⁻¹) (fun j => ?_) (fun j x hx => ?_)
  · have hne : ∀ x ∈ Metric.closedBall (center c q j) δ, dot (x 0) (x 0) + m ^ 2 ≠ 0 :=
      fun x hx => ((mul_pos hκ (by positivity)).trans_le (cell_facts hq hc hx).1).ne'
    have he : ContinuousOn (fun x : Loops 1 => electron m (x 0))
        (Metric.closedBall (center c q j) δ) :=
      (continuousOn_electron m).comp (continuous_apply 0).continuousOn hne
    simp only [value_tadpole]
    exact (traceCLM.continuous.comp_continuousOn he).smul continuousOn_const
  · obtain ⟨h1, -, -, -⟩ := cell_facts hq hc hx
    rw [value_tadpole']
    refine (norm_imag_smul_one _).trans ?_
    rw [abs_mul]
    calc |4 * m| * |(dot (x 0) (x 0) + m ^ 2)⁻¹|
        ≤ |4 * m| * ((kappa m q)⁻¹ * (1 + (j : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_le_of_lower hκ (by positivity) h1) (abs_nonneg _)
      _ = |4 * m| * (kappa m q)⁻¹ * (1 + (j : ℝ) ^ 2)⁻¹ := by ring

theorem loop_after (hm : m ≠ 0) (hq : 0 < dot q q)
    (hc : ∀ u ∈ Metric.closedBall c δ, good m q u) :
    Integrable ((cells c δ q).indicator fun x : Loops 1 => value [tadpole m] (x 0 + q)) := by
  have hκ := kappa_pos hm hq
  refine integrable_cells (C := |4 * m| * (kappa m q)⁻¹ * 5) (fun j => ?_) (fun j x hx => ?_)
  · have hne : ∀ x ∈ Metric.closedBall (center c q j) δ,
        dot (x 0 + q) (x 0 + q) + m ^ 2 ≠ 0 :=
      fun x hx => ((mul_pos hκ (by positivity)).trans_le (cell_facts hq hc hx).2.1).ne'
    have he : ContinuousOn (fun x : Loops 1 => electron m (x 0 + q))
        (Metric.closedBall (center c q j) δ) :=
      (continuousOn_electron m).comp ((continuous_apply 0).add continuous_const).continuousOn hne
    simp only [value_tadpole]
    exact (traceCLM.continuous.comp_continuousOn he).smul continuousOn_const
  · obtain ⟨-, h2, -, -⟩ := cell_facts hq hc hx
    rw [value_tadpole']
    refine (norm_imag_smul_one _).trans ?_
    rw [abs_mul]
    have hs := shift_le (j : ℝ)
    calc |4 * m| * |(dot (x 0 + q) (x 0 + q) + m ^ 2)⁻¹|
        ≤ |4 * m| * ((kappa m q)⁻¹ * (1 + ((j : ℝ) + 1) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_le_of_lower hκ (by positivity) h2) (abs_nonneg _)
      _ ≤ |4 * m| * ((kappa m q)⁻¹ * (5 * (1 + (j : ℝ) ^ 2)⁻¹)) := by
          gcongr
      _ = |4 * m| * (kappa m q)⁻¹ * 5 * (1 + (j : ℝ) ^ 2)⁻¹ := by ring

theorem loop_inserted (hm : m ≠ 0) (hq : 0 < dot q q)
    (hc : ∀ u ∈ Metric.closedBall c δ, good m q u) (i : Fin 4) :
    Integrable ((cells c δ q).indicator fun x : Loops 1 => radiation [tadpole m] (x 0) q i) := by
  have hκ := kappa_pos hm hq
  set R := ‖q‖ + (‖c‖ + δ)
  refine integrable_cells (C := 6 * |4 * m| * R * (kappa m q)⁻¹ * (kappa m q)⁻¹)
    (fun j => ?_) (fun j x hx => ?_)
  · have hne : ∀ x ∈ Metric.closedBall (center c q j) δ, dot (x 0) (x 0) + m ^ 2 ≠ 0 :=
      fun x hx => ((mul_pos hκ (by positivity)).trans_le (cell_facts hq hc hx).1).ne'
    have hne' : ∀ x ∈ Metric.closedBall (center c q j) δ,
        dot (x 0 + q) (x 0 + q) + m ^ 2 ≠ 0 :=
      fun x hx => ((mul_pos hκ (by positivity)).trans_le (cell_facts hq hc hx).2.1).ne'
    have hea : ContinuousOn (fun x : Loops 1 => electron m (x 0 + q))
        (Metric.closedBall (center c q j) δ) :=
      (continuousOn_electron m).comp ((continuous_apply 0).add continuous_const).continuousOn hne'
    have heb : ContinuousOn (fun x : Loops 1 => electron m (x 0))
        (Metric.closedBall (center c q j) δ) :=
      (continuousOn_electron m).comp (continuous_apply 0).continuousOn hne
    simp only [radiation_tadpole]
    exact (traceCLM.continuous.comp_continuousOn ((hea.mul continuousOn_const).mul heb)).smul
      continuousOn_const
  · obtain ⟨h1, h2, h3, h4⟩ := cell_facts hq hc hx
    have hδ : 0 ≤ δ := dist_nonneg.trans (Metric.mem_closedBall.mp hx)
    have hR : 0 ≤ R := by positivity
    rw [radiation_tadpole']
    refine (norm_imag_smul_one _).trans ?_
    set a := x 0 + q
    set b := x 0
    set X := |(dot a a + m ^ 2)⁻¹|
    set Y := |(dot b b + m ^ 2)⁻¹|
    set s0 := (1 + (j : ℝ) ^ 2)⁻¹
    set κ := kappa m q
    have e : |4 * m * dot (a + b) (Pi.single i 1) *
        ((dot a a + m ^ 2)⁻¹ * (dot b b + m ^ 2)⁻¹)| =
        |4 * m| * |dot (a + b) (Pi.single i 1)| * (X * Y) := by
      simp only [X, Y, abs_mul]
    rw [e]
    have hd : |dot (a + b) (Pi.single i 1)| ≤ ‖a‖ + ‖b‖ :=
      (abs_dot_single_le _ i).trans (norm_add_le _ _)
    have hX : X ≤ κ⁻¹ * (1 + ((j : ℝ) + 1) ^ 2)⁻¹ :=
      inv_le_of_lower hκ (by positivity) h2
    have hY : Y ≤ κ⁻¹ * s0 := inv_le_of_lower hκ (by positivity) h1
    have hX5 : X ≤ κ⁻¹ * (5 * s0) :=
      hX.trans (mul_le_mul_of_nonneg_left (shift_le (j : ℝ)) (inv_nonneg.2 hκ.le))
    have hRκ : 0 ≤ R * κ⁻¹ := mul_nonneg hR (inv_nonneg.2 hκ.le)
    have haX : ‖a‖ * X ≤ R * κ⁻¹ := by
      have hne : (1 + ((j : ℝ) + 1) ^ 2) ≠ 0 := by positivity
      calc ‖a‖ * X
          ≤ (R * (1 + ((j : ℝ) + 1) ^ 2)) * (κ⁻¹ * (1 + ((j : ℝ) + 1) ^ 2)⁻¹) :=
            mul_le_mul h4 hX (abs_nonneg _) (by positivity)
        _ = R * κ⁻¹ := by rw [mul_mul_mul_comm, mul_inv_cancel₀ hne, mul_one]
    have hbY : ‖b‖ * Y ≤ R * κ⁻¹ := by
      have hne : (1 + (j : ℝ) ^ 2) ≠ 0 := by positivity
      calc ‖b‖ * Y ≤ (R * (1 + (j : ℝ) ^ 2)) * (κ⁻¹ * s0) :=
            mul_le_mul h3 hY (abs_nonneg _) (by positivity)
        _ = R * κ⁻¹ := by rw [mul_mul_mul_comm, mul_inv_cancel₀ hne, mul_one]
    calc |4 * m| * |dot (a + b) (Pi.single i 1)| * (X * Y)
        ≤ |4 * m| * (‖a‖ + ‖b‖) * (X * Y) := by gcongr
      _ = |4 * m| * ((‖a‖ * X) * Y + (‖b‖ * Y) * X) := by ring
      _ ≤ |4 * m| * ((R * κ⁻¹) * (κ⁻¹ * s0) + (R * κ⁻¹) * (κ⁻¹ * (5 * s0))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul haX hY (abs_nonneg _) hRκ)
              (mul_le_mul hbY hX5 (abs_nonneg _) hRκ)) (abs_nonneg _)
      _ = 6 * |4 * m| * R * κ⁻¹ * κ⁻¹ * s0 := by ring

/-- The traced loop cut off to the row of cubes. -/
def loopBatch (hm : m ≠ 0) (hq : 0 < dot q q) (c : Four) (δ : ℝ)
    (hc : ∀ u ∈ Metric.closedBall c δ, good m q u) : Batch (volume : Measure (Loops 1)) q where
  terms := cut (cells c δ q) fun _ => [tadpole m]
  r x := x 0
  safe := Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ cells c δ q
    · simp only [cut, ite_eq_left hx]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨h1, h2, -, -⟩ := cell_facts hq hc hj
      have hκ := kappa_pos hm hq
      exact ⟨away_tadpole ((mul_pos hκ (by positivity)).trans_le h1).ne',
        away_tadpole ((mul_pos hκ (by positivity)).trans_le h2).ne'⟩
    · simp [cut, hx, away]
  before := (loop_before hm hq hc).congr
    (Filter.Eventually.of_forall fun x => (value_cut _ _ (fun x : Loops 1 => x 0) x).symm)
  after := (loop_after hm hq hc).congr
    (Filter.Eventually.of_forall fun x => (value_cut _ _ (fun x : Loops 1 => x 0 + q) x).symm)
  inserted i := (loop_inserted hm hq hc i).congr
    (Filter.Eventually.of_forall fun x => (radiation_cut _ _ (fun x : Loops 1 => x 0) x i).symm)

/-- The row of cubes repeats with period `q`, so the loop is closed under the shift by `q`.
Its cutoff depends on `q`. -/
def loop (hm : m ≠ 0) (hq : 0 < dot q q) (c : Four) (δ : ℝ)
    (hc : ∀ u ∈ Metric.closedBall c δ, good m q u) : Closed 1 q where
  batch := loopBatch hm hq c δ hc
  shift := fun _ => q
  fixed := Filter.Eventually.of_forall fun x => by
    show cut (cells c δ q) (fun _ => [tadpole m]) (x + fun _ => q) =
      cut (cells c δ q) (fun _ => [tadpole m]) x
    unfold cut
    by_cases hx : x ∈ cells c δ q
    · rw [ite_eq_left hx, ite_eq_left ((mem_cells_shift x).2 hx)]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx ((mem_cells_shift x).1 h)]
  routed := Filter.Eventually.of_forall fun _ => rfl

/-- At each loop momentum the terms of the loop are none or the traced loop. -/
theorem loop_form (hm : m ≠ 0) (hq : 0 < dot q q) (c : Four) (δ : ℝ)
    (hc : ∀ u ∈ Metric.closedBall c δ, good m q u) (x : Loops 1) :
    (loop hm hq c δ hc).batch.terms x = [] ∨ (loop hm hq c δ hc).batch.terms x = [tadpole m] :=
  cut_cases (cells c δ q) (fun _ => [tadpole m]) x

/-- If the cubes lie on one side of a hyperplane `{u | dot u w = 0}` containing `q`, the
vertex correction of the loop is not zero: `m` times the imaginary part of the trace of
`∑ i, w i • correction i` is the integral of a positive function. -/
theorem loop_correction_ne (hm : m ≠ 0) (hq : 0 < dot q q) (hδ : 0 < δ)
    (hc : ∀ u ∈ Metric.closedBall c δ, good m q u) {w : Four} (hw : dot q w = 0)
    (hpos : ∀ u ∈ Metric.closedBall c δ, 0 < dot u w) :
    (loop hm hq c δ hc).batch.correction ≠ 0 := by
  set b := (loop hm hq c δ hc).batch
  set S := cells c δ q
  let ρ : Loops 1 → ℝ := fun x => 16 * m ^ 2 * dot (x 0 + q + x 0) w *
    ((dot (x 0 + q) (x 0 + q) + m ^ 2)⁻¹ * (dot (x 0) (x 0) + m ^ 2)⁻¹)
  have hF : ∀ i, Integrable (fun x => radiation (b.terms x) (b.r x) q i) := b.inserted
  have hsum : ∀ (v : Four) (Z : ℝ),
      ∑ i, w i * (4 * (4 * m * dot v (Pi.single i 1) * Z)) = 16 * m * dot v w * Z := by
    intro v Z
    simp [Fin.sum_univ_four, QED.dot_expand]
    ring
  have hpt : ∀ x,
      m * ∑ i, w i * imTrace (radiation (b.terms x) (b.r x) q i) = S.indicator ρ x := by
    intro x
    change m * ∑ i, w i * imTrace (radiation (cut S (fun _ => [tadpole m]) x) (x 0) q i) = _
    by_cases hx : x ∈ S
    · simp only [cut, ite_eq_left hx, Set.indicator_of_mem hx, radiation_tadpole',
        imTrace_imag_smul_one]
      rw [hsum]
      simp only [ρ]
      ring
    · simp [cut, hx, radiation]
  have hρ : ∀ x ∈ S, 0 < ρ x := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨h1, h2, -, -⟩ := cell_facts hq hc hj
    have hu := hpos _ (cell_decomp hj)
    have hv : dot (x 0 + q + x 0) w = 2 * dot (x 0 - (j : ℝ) • q) w := by
      have h : dot (x 0 + q + x 0) w - 2 * dot (x 0 - (j : ℝ) • q) w =
          (2 * (j : ℝ) + 1) * dot q w := by
        simp only [QED.dot_expand, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hw, mul_zero] at h
      linarith
    have hκ := kappa_pos hm hq
    have hDa : 0 < dot (x 0 + q) (x 0 + q) + m ^ 2 := (mul_pos hκ (by positivity)).trans_le h2
    have hDb : 0 < dot (x 0) (x 0) + m ^ 2 := (mul_pos hκ (by positivity)).trans_le h1
    have hm2 : 0 < m ^ 2 := by positivity
    show 0 < 16 * m ^ 2 * dot (x 0 + q + x 0) w *
      ((dot (x 0 + q) (x 0 + q) + m ^ 2)⁻¹ * (dot (x 0) (x 0) + m ^ 2)⁻¹)
    rw [hv]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hm2) (by linarith))
      (mul_pos (inv_pos.2 hDa) (inv_pos.2 hDb))
  have hint : Integrable (fun x => m * ∑ i, w i * imTrace (radiation (b.terms x) (b.r x) q i)) :=
    (integrable_finsetSum _ fun i _ => (imTrace.integrable_comp (hF i)).const_mul (w i)).const_mul m
  have hint' : Integrable (S.indicator ρ) := hint.congr (Filter.Eventually.of_forall hpt)
  have hnn : 0 ≤ S.indicator ρ := fun x => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact (hρ x hx).le
    · rw [Set.indicator_of_notMem hx]
      rfl
  have hposint : 0 < ∫ x, S.indicator ρ x := by
    rw [integral_pos_iff_support_of_nonneg hnn hint']
    refine lt_of_lt_of_le (Metric.measure_closedBall_pos volume (center c q 0) hδ)
      (measure_mono fun x hx => ?_)
    have hxS : x ∈ S := Set.mem_iUnion.mpr ⟨0, hx⟩
    rw [Function.mem_support, Set.indicator_of_mem hxS]
    exact (hρ x hxS).ne'
  intro h0
  have hz : ∀ i, ∫ x, imTrace (radiation (b.terms x) (b.r x) q i) = 0 := by
    intro i
    have key : ∫ x, imTrace (radiation (b.terms x) (b.r x) q i) = imTrace (b.correction i) :=
      imTrace.integral_comp_comm (hF i)
    rw [key, h0]
    simp
  have e1 : ∫ x, m * ∑ i, w i * imTrace (radiation (b.terms x) (b.r x) q i) =
      m * ∫ x, ∑ i, w i * imTrace (radiation (b.terms x) (b.r x) q i) := integral_const_mul m _
  have e2 : ∫ x, ∑ i, w i * imTrace (radiation (b.terms x) (b.r x) q i) =
      ∑ i, ∫ x, w i * imTrace (radiation (b.terms x) (b.r x) q i) :=
    integral_finsetSum _ fun i _ => (imTrace.integrable_comp (hF i)).const_mul (w i)
  have e3 : ∀ i, ∫ x, w i * imTrace (radiation (b.terms x) (b.r x) q i) =
      w i * ∫ x, imTrace (radiation (b.terms x) (b.r x) q i) :=
    fun i => integral_const_mul (w i) _
  have hsum0 : ∫ x, m * ∑ i, w i * imTrace (radiation (b.terms x) (b.r x) q i) = 0 := by
    rw [e1, e2]
    simp only [e3, hz, mul_zero, Finset.sum_const_zero]
  have : ∫ x, S.indicator ρ x = 0 :=
    (integral_congr_ae (Filter.Eventually.of_forall hpt)).symm.trans hsum0
  linarith

/-- **The offset matters.** For the row centered at the origin, `x ↦ -x - q` maps the row to
itself and reverses the sign of the inserted terms, so the vertex correction is zero. -/
theorem loop_correction_centered (hm : m ≠ 0) (hq : 0 < dot q q)
    (hc : ∀ u ∈ Metric.closedBall (0 : Four) δ, good m q u) :
    (loop hm hq 0 δ hc).batch.correction = 0 := by
  funext i
  have hodd : ∀ x : Loops 1,
      radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) (-(fun _ => q) - x : Loops 1))
          ((-(fun _ => q) - x : Loops 1) 0) q i =
        -radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i := by
    intro x
    by_cases hx : x ∈ cells 0 δ q
    · have hx' : (-(fun _ => q) - x : Loops 1) ∈ cells 0 δ q := (mem_cells_reflect x).2 hx
      simp only [cut, ite_eq_left hx, ite_eq_left hx']
      exact radiation_tadpole_reflect m (x 0) q i
    · have hx' : (-(fun _ => q) - x : Loops 1) ∉ cells 0 δ q :=
        fun h => hx ((mem_cells_reflect x).1 h)
      simp [cut, hx, hx', radiation]
  have h1 : ∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i =
      -∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i := by
    calc ∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i
        = ∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) (-(fun _ => q) - x : Loops 1))
            ((-(fun _ => q) - x : Loops 1) 0) q i :=
          (integral_sub_left_eq_self (fun y : Loops 1 =>
            radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) y) (y 0) q i) volume
            (-(fun _ => q))).symm
      _ = ∫ x, -radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i :=
          integral_congr_ae (Filter.Eventually.of_forall hodd)
      _ = -∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i :=
          integral_neg _
  show ∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i = 0
  refine QED.eq_of_add_self_eq ?_
  calc (∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i) +
        ∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i
      = (∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i) +
          -∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x) (x 0) q i :=
        congrArg (fun z => (∫ x, radiation (cut (cells 0 δ q) (fun _ => [tadpole m]) x)
          (x 0) q i) + z) h1
    _ = 0 + 0 := by rw [add_neg_cancel, add_zero]

end Loop

/-- **A formal closed loop with a nonzero vertex correction.** For every mass `m ≠ 0` and
every spacelike `q` there is a closed loop whose vertex correction is not zero and whose
terms at each loop momentum are none or the traced electron loop with one scalar vertex.
The proof cuts the loop off to a row of small cubes that repeats with period `q` and lies
on one side of a hyperplane containing `q`, so the cutoff depends on `q`. The loop is not a
QED subgraph: its link matrix is `1` and it is not connected to the open line. -/
theorem closed_nonvacuous {m : ℝ} {q : Four} (hm : m ≠ 0) (hq : 0 < dot q q) :
    ∃ cl : Closed 1 q, (∀ x, cl.batch.terms x = [] ∨ cl.batch.terms x = [tadpole m]) ∧
      cl.batch.correction ≠ 0 := by
  obtain ⟨w, v, hw, hv⟩ : ∃ w v : Four, dot q w = 0 ∧ 0 < dot v w := by
    by_cases h0 : q 0 = 0
    · refine ⟨Pi.single 0 1, -Pi.single 0 1, ?_, ?_⟩ <;> simp [QED.dot_expand, h0]
    · refine ⟨![q 1, q 0, 0, 0], ![-q 1, q 0, 0, 0], ?_, ?_⟩
      · simp [QED.dot_expand]
        ring
      · simp [QED.dot_expand]
        nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (q 1)]
  have hm2 : 0 < m ^ 2 := by positivity
  have hγ : Continuous fun τ : ℝ =>
      dot q q * (dot (τ • v) (τ • v) + m ^ 2) - 2 * dot q (τ • v) ^ 2 := by
    simp only [QED.dot_expand, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hz1 : dot (0 : Four) 0 = 0 := by simp [QED.dot_expand]
  have hz2 : dot q (0 : Four) = 0 := by simp [QED.dot_expand]
  have h0 : dot q q * m ^ 2 / 2 < dot q q * (dot ((0 : ℝ) • v) ((0 : ℝ) • v) + m ^ 2) -
      2 * dot q ((0 : ℝ) • v) ^ 2 := by
    rw [zero_smul, hz1, hz2]
    nlinarith [mul_pos hq hm2]
  obtain ⟨ε, hε, hτ⟩ :=
    Metric.eventually_nhds_iff.mp ((hγ.tendsto 0).eventually (lt_mem_nhds h0))
  have hτ0 : 0 < ε / 2 := half_pos hε
  have hgood : good m q ((ε / 2) • v) :=
    hτ (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]; exact half_lt_self hε)
  have hU : IsOpen {u : Four | good m q u ∧ 0 < dot u w} := by
    show IsOpen ({u : Four | dot q q * m ^ 2 / 2 < dot q q * (dot u u + m ^ 2) - 2 * dot q u ^ 2}
      ∩ {u : Four | 0 < dot u w})
    refine (isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)
    · simp only [QED.dot_expand]
      fun_prop
    · simp only [QED.dot_expand]
      fun_prop
  have hcU : (ε / 2) • v ∈ {u : Four | good m q u ∧ 0 < dot u w} := by
    refine ⟨hgood, ?_⟩
    have h : dot ((ε / 2) • v) w = ε / 2 * dot v w := by
      simp only [QED.dot_expand, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact mul_pos hτ0 hv
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp hU _ hcU
  have hsub :
      Metric.closedBall ((ε / 2) • v) (ε' / 2) ⊆ {u : Four | good m q u ∧ 0 < dot u w} :=
    (Metric.closedBall_subset_ball (half_lt_self hε')).trans hball
  exact ⟨loop hm hq ((ε / 2) • v) (ε' / 2) (fun u hu => (hsub hu).1),
    loop_form hm hq _ _ _,
    loop_correction_ne hm hq (half_pos hε') _ hw (fun u hu => (hsub hu).2)⟩

/-- **The centered row gives zero.** For every mass `m ≠ 0` and every spacelike `q`, the
same loop cut off to a row of cubes of some positive radius centered at the origin is a
closed loop, and its vertex correction is zero. -/
theorem closed_centered {m : ℝ} {q : Four} (hm : m ≠ 0) (hq : 0 < dot q q) :
    ∃ (δ : ℝ) (hc : ∀ u ∈ Metric.closedBall (0 : Four) δ, good m q u),
      0 < δ ∧ (loop hm hq 0 δ hc).batch.correction = 0 := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hU : IsOpen {u : Four | good m q u} := by
    show IsOpen {u : Four | dot q q * m ^ 2 / 2 < dot q q * (dot u u + m ^ 2) - 2 * dot q u ^ 2}
    refine isOpen_lt continuous_const ?_
    simp only [QED.dot_expand]
    fun_prop
  have h0 : (0 : Four) ∈ {u : Four | good m q u} := by
    show dot q q * m ^ 2 / 2 < dot q q * (dot (0 : Four) 0 + m ^ 2) - 2 * dot q (0 : Four) ^ 2
    have hz1 : dot (0 : Four) 0 = 0 := by simp [QED.dot_expand]
    have hz2 : dot q (0 : Four) = 0 := by simp [QED.dot_expand]
    rw [hz1, hz2]
    nlinarith [mul_pos hq hm2]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ h0
  have hsub : Metric.closedBall (0 : Four) (ε / 2) ⊆ {u : Four | good m q u} :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  exact ⟨ε / 2, fun u hu => hsub hu, half_pos hε, loop_correction_centered hm hq _⟩

open Topology in
/-- **`dressed` with a formal closed loop.** For spacelike `q` the expansion of
`dressed_nonvacuous` can carry, at first order, the closed loop of `closed_nonvacuous`.
The open line keeps the one-loop terms near zero and its nonzero self-energy. The terms of
the loop are none or the traced electron loop with one scalar vertex, and its vertex
correction is not zero. The loop is a formal `Closed` instance, not a QED subgraph. -/
theorem dressed_with_loop {m : ℝ} {p q : Four} (hm : m ≠ 0) (h : regular m p)
    (h' : regular m (p + q)) (hq : 0 < dot q q) :
    ∃ g : Expansion p q,
      (∀ᶠ x in 𝓝 (0 : Loops 1), (g 0).line.terms x = oneLoopTerms m 1 (x 0)) ∧
      (∀ x, (g 0).line.terms x = [] ∨ (g 0).line.terms x = oneLoopTerms m 1 (x 0)) ∧
      (g 0).selfEnergy p ≠ 0 ∧
      (∃ cl ∈ (g 0).cycles, (∀ x, cl.batch.terms x = [] ∨ cl.batch.terms x = [tadpole m]) ∧
        cl.batch.correction ≠ 0) ∧
      contractedSeries q (fun j => (g j).vertex) =
        (↑(propagator h' fun j => (g j).selfEnergy (p + q))⁻¹ : PowerSeries SpinMatrix) -
          ↑(propagator h fun j => (g j).selfEnergy p)⁻¹ := by
  obtain ⟨g, hnear, hform, hg, -, -⟩ := dressed_nonvacuous hm h h'
  obtain ⟨cl, hcl, hne⟩ := closed_nonvacuous hm hq
  let g' : Expansion p q := fun j => match j with
    | 0 => ⟨(g 0).line, (g 0).momentum, [cl]⟩
    | j + 1 => g (j + 1)
  exact ⟨g', hnear, hform, hg, ⟨cl, List.mem_singleton_self _, hcl, hne⟩, dressed h h' g'⟩

/-! ## A closed loop needs an unbounded cutoff -/

/-- **For `q ≠ 0`, a closed loop with a nonzero vertex correction needs unbounded support.**
If the terms of a closed loop vanish almost everywhere outside a bounded set, they vanish
almost everywhere, so its vertex correction is zero. The terms repeat under the shift,
which is not zero because it adds `q` to the routed momentum. -/
theorem correction_zero_of_bounded {n : ℕ} {q : Four} (cl : Closed n q) (hq : q ≠ 0)
    {B : Set (Loops n)} (hB : Bornology.IsBounded B)
    (hout : ∀ᵐ x, x ∉ B → cl.batch.terms x = []) : cl.batch.correction = 0 := by
  have hs : cl.shift ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := cl.routed.exists
    rw [h0, add_zero] at hx
    apply hq
    calc q = (cl.batch.r x + q) - cl.batch.r x := by abel
      _ = cl.batch.r x - cl.batch.r x := by rw [← hx]
      _ = 0 := sub_self _
  have h1 : ∀ j : ℕ, ∀ᵐ x, cl.batch.terms (x + (j : ℝ) • cl.shift + cl.shift) =
      cl.batch.terms (x + (j : ℝ) • cl.shift) := fun j =>
    (measurePreserving_add_right volume ((j : ℝ) • cl.shift)).quasiMeasurePreserving.ae cl.fixed
  have h2 : ∀ j : ℕ, ∀ᵐ x, x + (j : ℝ) • cl.shift ∉ B →
      cl.batch.terms (x + (j : ℝ) • cl.shift) = [] := fun j =>
    (measurePreserving_add_right volume ((j : ℝ) • cl.shift)).quasiMeasurePreserving.ae hout
  have hnil : ∀ᵐ x, cl.batch.terms x = [] := by
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with x hx hx'
    have hT : ∀ j : ℕ, cl.batch.terms (x + (j : ℝ) • cl.shift) = cl.batch.terms x := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hx j, ih]
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    have hpos : 0 < ‖cl.shift‖ := norm_pos_iff.2 hs
    obtain ⟨j, hj⟩ := exists_nat_gt ((R + ‖x‖) / ‖cl.shift‖)
    have hfar : x + (j : ℝ) • cl.shift ∉ B := by
      intro hmem
      have h3 := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at h3
      have h4 : ‖(j : ℝ) • cl.shift‖ ≤ ‖x + (j : ℝ) • cl.shift‖ + ‖x‖ := by
        calc ‖(j : ℝ) • cl.shift‖ = ‖(x + (j : ℝ) • cl.shift) - x‖ := by
              rw [add_sub_cancel_left]
          _ ≤ ‖x + (j : ℝ) • cl.shift‖ + ‖x‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_natCast] at h4
      have h5 : R + ‖x‖ < j * ‖cl.shift‖ := (div_lt_iff₀ hpos).1 hj
      linarith
    rw [← hT j]
    exact hx' j hfar
  funext i
  show ∫ x, radiation (cl.batch.terms x) (cl.batch.r x) q i = 0
  have h0 : (fun x => radiation (cl.batch.terms x) (cl.batch.r x) q i) =ᵐ[volume]
      fun _ => 0 := by
    filter_upwards [hnil] with x hx
    simp [hx, radiation]
  rw [integral_congr_ae h0, integral_zero]

/-! ## A single electron line needs a weight that vanishes on its mass shell -/

theorem insertNth_apply (t : ℝ) (y : Fin 3 → ℝ) :
    (Fin.insertNth 0 t y : Four) 0 = t ∧ (Fin.insertNth 0 t y : Four) 1 = y 0 ∧
      (Fin.insertNth 0 t y : Four) 2 = y 1 ∧ (Fin.insertNth 0 t y : Four) 3 = y 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem dot_insertNth (t : ℝ) (y : Fin 3 → ℝ) :
    dot (Fin.insertNth 0 t y : Four) (Fin.insertNth 0 t y) =
      -(t * t) + (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := insertNth_apply t y
  rw [QED.dot_expand, h0, h1, h2, h3]
  ring

open Filter Asymptotics Topology in
/-- Let `m ≠ 0` and let the weight `w` be continuous. At fixed spatial momentum `y`, let `t₀`
be an energy on the mass shell at which the weight is not zero. Then the weighted inverse
of `k·k + m²` is not integrable over the energy: near `t₀` it behaves like the inverse
distance to `t₀`. -/
theorem slice_not_integrable {m : ℝ} (hm : m ≠ 0) {w : Four → ℝ} (hw : Continuous w)
    (y : Fin 3 → ℝ) {t₀ : ℝ}
    (ht₀ : dot (Fin.insertNth 0 t₀ y : Four) (Fin.insertNth 0 t₀ y) + m ^ 2 = 0)
    (hw0 : w (Fin.insertNth 0 t₀ y) ≠ 0) :
    ¬ Integrable (fun t : ℝ => w (Fin.insertNth 0 t y) *
      (dot (Fin.insertNth 0 t y : Four) (Fin.insertNth 0 t y) + m ^ 2)⁻¹) := by
  intro hint
  rw [dot_insertNth] at ht₀
  have hs0 : 0 < y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + m ^ 2 := by
    have : 0 < m ^ 2 := by positivity
    nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2)]
  have h2 : t₀ + t₀ ≠ 0 := by
    intro h
    have ht : t₀ = 0 := by linarith
    rw [ht] at ht₀
    linarith
  have hden : ∀ t : ℝ, dot (Fin.insertNth 0 t y : Four) (Fin.insertNth 0 t y) + m ^ 2 =
      (t₀ - t) * (t₀ + t) := by
    intro t
    rw [dot_insertNth]
    linear_combination ht₀
  have hcont : Continuous fun t : ℝ => (Fin.insertNth 0 t y : Four) :=
    Continuous.finInsertNth 0 continuous_id continuous_const
  set ψ : ℝ → ℝ := fun t => -w (Fin.insertNth 0 t y) / (t₀ + t) with hψ
  have hψc : ContinuousAt ψ t₀ :=
    ((hw.comp hcont).neg.continuousAt).div (continuous_const_add t₀).continuousAt h2
  have hψE : ψ t₀ ≠ 0 := div_ne_zero (neg_ne_zero.2 hw0) h2
  have hO : (fun t => (t - t₀)⁻¹) =O[𝓝[≠] t₀] fun t => w (Fin.insertNth 0 t y) *
      (dot (Fin.insertNth 0 t y : Four) (Fin.insertNth 0 t y) + m ^ 2)⁻¹ := by
    have h1 : (fun t => (ψ t)⁻¹) =O[𝓝[≠] t₀] (fun _ => (1 : ℝ)) :=
      ((hψc.inv₀ hψE).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have h3 := h1.mul (isBigO_refl (fun t => w (Fin.insertNth 0 t y) *
      (dot (Fin.insertNth 0 t y : Four) (Fin.insertNth 0 t y) + m ^ 2)⁻¹) (𝓝[≠] t₀))
    refine h3.congr' ?_ (Eventually.of_forall fun t => one_mul _)
    have hne : ∀ᶠ t in 𝓝[≠] t₀, t ≠ t₀ := self_mem_nhdsWithin
    have hsum : ∀ᶠ t in 𝓝[≠] t₀, t₀ + t ≠ 0 :=
      ((continuous_const_add t₀).continuousAt.eventually_ne h2).filter_mono nhdsWithin_le_nhds
    have hwt : ∀ᶠ t in 𝓝[≠] t₀, w (Fin.insertNth 0 t y) ≠ 0 :=
      ((hw.comp hcont).continuousAt.eventually_ne hw0).filter_mono nhdsWithin_le_nhds
    filter_upwards [hne, hsum, hwt] with t ht ht' h6
    rw [hden]
    have h4 : t₀ - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    have h5 : t - t₀ ≠ 0 := sub_ne_zero.2 ht
    simp only [hψ]
    field_simp
    ring
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hO
    (ne_of_lt (by linarith : t₀ - 1 < t₀ + 1))
    (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
    (hint.intervalIntegrable (a := t₀ - 1) (b := t₀ + 1))

/-- Let `m ≠ 0`. A continuous weight that is not zero at some point `k₀` of the mass shell
does not make the inverse of `k·k + m²` integrable over four-momentum. -/
theorem not_integrable_shell {m : ℝ} (hm : m ≠ 0) {w : Four → ℝ} (hw : Continuous w)
    {k₀ : Four} (hk₀ : dot k₀ k₀ + m ^ 2 = 0) (hw0 : w k₀ ≠ 0) :
    ¬ Integrable (fun k : Four => w k * (dot k k + m ^ 2)⁻¹) := by
  intro hf
  have he := MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have hf' := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  rw [Measure.volume_eq_prod] at hf'
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin 3 → ℝ, (Fin.insertNth 0 (k₀ 0) y₀ : Four) = k₀ :=
    ⟨fun i => k₀ i.succ, by funext i; fin_cases i <;> rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : (Fin 3 → ℝ) → ℝ,
      ∀ y, S y = y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + m ^ 2 := ⟨_, fun _ => rfl⟩
  have hSc : Continuous S := by
    rw [show S = fun y => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + m ^ 2 from funext hSd]
    fun_prop
  have hS : ∀ y, 0 < S y := fun y => by
    rw [hSd]
    have : 0 < m ^ 2 := by positivity
    nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2)]
  have hS₀ : k₀ 0 * k₀ 0 = S y₀ := by
    have h := hk₀
    rw [← hy₀, dot_insertNth] at h
    rw [hSd]
    linarith
  -- The energy on the shell is a continuous function of the spatial momentum.
  obtain ⟨E, hE⟩ : ∃ E : (Fin 3 → ℝ) → ℝ, ∀ y, E y = k₀ 0 * Real.sqrt (S y / S y₀) :=
    ⟨_, fun _ => rfl⟩
  have hEc : Continuous E := by
    rw [show E = fun y => k₀ 0 * Real.sqrt (S y / S y₀) from funext hE]
    exact continuous_const.mul ((hSc.div_const _).sqrt)
  have hE₀ : E y₀ = k₀ 0 := by
    rw [hE, div_self (hS y₀).ne', Real.sqrt_one, mul_one]
  have hEE : ∀ y, E y * E y = S y := by
    intro y
    rw [hE]
    have h2 := Real.mul_self_sqrt (div_nonneg (hS y).le (hS y₀).le)
    have h3 : k₀ 0 * Real.sqrt (S y / S y₀) * (k₀ 0 * Real.sqrt (S y / S y₀)) =
        (k₀ 0 * k₀ 0) * (Real.sqrt (S y / S y₀) * Real.sqrt (S y / S y₀)) := by ring
    rw [h3, h2, hS₀, mul_div_cancel₀ _ (hS y₀).ne']
  have hroot : ∀ y : Fin 3 → ℝ,
      dot (Fin.insertNth 0 (E y) y : Four) (Fin.insertNth 0 (E y) y) + m ^ 2 = 0 := by
    intro y
    rw [dot_insertNth, hEE, hSd]
    ring
  have hφ : Continuous fun y : Fin 3 → ℝ => w (Fin.insertNth 0 (E y) y) :=
    hw.comp (Continuous.finInsertNth 0 hEc continuous_id)
  have hU : volume {y : Fin 3 → ℝ | w (Fin.insertNth 0 (E y) y) ≠ 0} ≠ 0 := by
    refine (IsOpen.measure_pos volume (isOpen_ne_fun hφ continuous_const) ⟨y₀, ?_⟩).ne'
    show w (Fin.insertNth 0 (E y₀) y₀) ≠ 0
    rw [hE₀, hy₀]
    exact hw0
  obtain ⟨y, hyU, hy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hU (ae_restrict_of_ae hf'.prod_left_ae)
  exact slice_not_integrable hm hw y (hroot y) hyU hy

/-- **A damped propagator is integrable only if the weight vanishes on the shell.** Let
`m ≠ 0`. If a continuous weight is not zero at some point `k₀` of the mass shell of `p - k`,
the damped electron propagator is not Lebesgue integrable over the loop momentum `k`. Near
`k₀` it behaves like the inverse distance to the shell. -/
theorem not_integrable_damped {m : ℝ} (hm : m ≠ 0) {w : Four → ℝ} (hw : Continuous w)
    {p k₀ : Four} (hk₀ : dot (p + -k₀) (p + -k₀) + m ^ 2 = 0) (hw0 : w k₀ ≠ 0) :
    ¬ Integrable (fun k : Four => w k • electron m (p + -k)) := by
  intro hf
  have h1 := (imTrace.integrable_comp hf).comp_sub_left p
  have hk : p - (p + -k₀) = k₀ := by abel
  refine not_integrable_shell hm (w := fun k => 4 * m * w (p - k))
    (continuous_const.mul (hw.comp (continuous_const.sub continuous_id))) hk₀
    (by simp only [hk]; exact mul_ne_zero (mul_ne_zero four_ne_zero hm) hw0)
    (h1.congr (Filter.Eventually.of_forall fun k => ?_))
  beta_reduce
  have hk' : p + -(p - k) = k := by abel
  rw [hk']
  change (Matrix.trace (w (p - k) • electron m k)).im = _
  rw [Matrix.trace_smul, Complex.smul_im, imTrace_electron, smul_eq_mul]
  ring

/-- **A batch made of one weighted electron line: the weight vanishes on the mass shell.**
Let `m ≠ 0`. Let the terms of a one-loop batch be, at every loop momentum `x`, a single
electron line of mass `m` with momentum `p - x 0` and a continuous weight `w`. Then `w` is
zero at every point `k` of the mass shell of the line: otherwise the first integral of the
batch diverges. -/
theorem weight_vanishes_on_shell {m : ℝ} {p q : Four} (hm : m ≠ 0) {w : Four → ℝ}
    (hw : Continuous w) (b : Batch (volume : Measure (Loops 1)) q)
    (hb : ∀ x, b.terms x = [⟨m, [(1, -x 0)], w (x 0) • LinearMap.id⟩])
    (hr : ∀ x, b.r x = p) {k : Four} (hk : dot (p + -k) (p + -k) + m ^ 2 = 0) : w k = 0 := by
  by_contra hw0
  have h := b.before
  have hval : (fun x => value (b.terms x) (b.r x)) =
      fun x : Loops 1 => w (x 0) • electron m (p + -x 0) := by
    funext x
    rw [hb, hr]
    simp [value, chain]
  rw [hval] at h
  have he := MeasurePreserving.symm _ (volume_preserving_funUnique (Fin 1) Four)
  exact not_integrable_damped hm hw hk hw0
    ((he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h)

/-- The momentum `p - (m, 0, 0, 0)` is on the mass shell of `p - k`. -/
theorem shell_of_single (m : ℝ) (p : Four) :
    dot (p + -(p + -Pi.single 0 m)) (p + -(p + -Pi.single 0 m)) + m ^ 2 = 0 := by
  have h : p + -(p + -Pi.single 0 m) = Pi.single 0 m := by abel
  have e0 : (Pi.single 0 m : Four) 0 = m := by simp
  have e1 : (Pi.single 0 m : Four) 1 = 0 := by simp
  have e2 : (Pi.single 0 m : Four) 2 = 0 := by simp
  have e3 : (Pi.single 0 m : Four) 3 = 0 := by simp
  rw [h, QED.dot_expand, e0, e1, e2, e3]
  ring

/-- **No batch consists of a single damped electron line.** Let `m ≠ 0`. There is no one-loop
batch whose terms are, at every loop momentum `x`, a single electron line of mass `m` with
momentum `p - x 0` and a continuous weight without zeros, for example a Gaussian in the loop
momentum: the weight would have to vanish on the mass shell (`weight_vanishes_on_shell`). -/
theorem no_damped_batch {m : ℝ} {p q : Four} (hm : m ≠ 0) {w : Four → ℝ} (hw : Continuous w)
    (hw0 : ∀ k, w k ≠ 0) (b : Batch (volume : Measure (Loops 1)) q)
    (hb : ∀ x, b.terms x = [⟨m, [(1, -x 0)], w (x 0) • LinearMap.id⟩])
    (hr : ∀ x, b.r x = p) : False :=
  hw0 _ (weight_vanishes_on_shell hm hw b hb hr (shell_of_single m p))

/-! ## A weight with the squared denominators as a factor -/

section Weighted
variable (m : ℝ) (p q : Four)

/-- The denominator of an electron line with momentum `r - k`. -/
def den (r k : Four) : ℝ := dot (r + -k) (r + -k) + m ^ 2

/-- The numerator of an electron propagator. -/
def numer (r : Four) : SpinMatrix :=
  slash gam r + (Complex.I * (m : ℂ)) • (1 : SpinMatrix)

theorem electron_eq_numer (r k : Four) :
    electron m (r + -k) = (den m r k)⁻¹ • numer m (r + -k) := rfl

/-- A weight that vanishes exactly on the shells of `p - k` and `p + q - k`. -/
def shellWeight (k : Four) : ℝ := den m p k ^ 2 * den m (p + q) k ^ 2

/-- The loop momenta off both shells. -/
def offShells : Set (Loops 1) := {x | den m p (x 0) ≠ 0 ∧ den m (p + q) (x 0) ≠ 0}

open Classical in
/-- One electron line with the weight `shellWeight`, and no terms on the shells. -/
def weightedTerms (x : Loops 1) : List Term :=
  if x ∈ offShells m p q then [⟨m, [(1, -x 0)], shellWeight m p q (x 0) • LinearMap.id⟩]
  else []

theorem continuous_den (r : Four) : Continuous fun k : Four => den m r k :=
  (continuous_shell m).comp (continuous_const.add continuous_neg)

theorem continuous_numer : Continuous fun k : Four => numer m k := by
  unfold numer
  simp only [Soft.slash]
  fun_prop

theorem value_weighted (x : Loops 1) (r : Four) :
    value (weightedTerms m p q x) r =
      (offShells m p q).indicator
        (fun x => shellWeight m p q (x 0) • electron m (r + -x 0)) x := by
  by_cases hx : x ∈ offShells m p q
  · simp [weightedTerms, hx, value, chain]
  · simp [weightedTerms, hx, value]

theorem radiation_weighted (x : Loops 1) (r : Four) (i : Fin 4) :
    radiation (weightedTerms m p q x) r q i =
      (offShells m p q).indicator (fun x => shellWeight m p q (x 0) •
        (electron m (r + q + -x 0) * gam i * electron m (r + -x 0))) x := by
  by_cases hx : x ∈ offShells m p q
  · simp [weightedTerms, hx, radiation, attach, chain]
  · simp [weightedTerms, hx, radiation]

theorem away_weighted (x : Loops 1) :
    away (weightedTerms m p q x) p ∧ away (weightedTerms m p q x) (p + q) := by
  by_cases hx : x ∈ offShells m p q
  · simp only [weightedTerms, ite_eq_left hx]
    constructor
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      exact hx.1
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      exact hx.2
  · simp [weightedTerms, hx, away]

/-- The integrand at `p`, as a continuous function. -/
def weightedBefore (x : Loops 1) : SpinMatrix :=
  (den m p (x 0) * den m (p + q) (x 0) ^ 2) • numer m (p + -x 0)

/-- The integrand at `p + q`, as a continuous function. -/
def weightedAfter (x : Loops 1) : SpinMatrix :=
  (den m p (x 0) ^ 2 * den m (p + q) (x 0)) • numer m (p + q + -x 0)

/-- The inserted integrand, as a continuous function. -/
def weightedInserted (i : Fin 4) (x : Loops 1) : SpinMatrix :=
  (den m p (x 0) * den m (p + q) (x 0)) • (numer m (p + q + -x 0) * gam i * numer m (p + -x 0))

theorem not_offShells {x : Loops 1} (hx : x ∉ offShells m p q) :
    den m p (x 0) = 0 ∨ den m (p + q) (x 0) = 0 := by
  by_contra h
  exact hx (not_or.mp h)

theorem before_eq (x : Loops 1) :
    value (weightedTerms m p q x) p = weightedBefore m p q x := by
  rw [value_weighted]
  by_cases hx : x ∈ offShells m p q
  · rw [Set.indicator_of_mem hx, weightedBefore, electron_eq_numer, smul_smul, shellWeight]
    congr 1
    have h1 := hx.1
    field_simp
  · rw [Set.indicator_of_notMem hx, weightedBefore]
    rcases not_offShells m p q hx with h | h <;> simp [h]

theorem after_eq (x : Loops 1) :
    value (weightedTerms m p q x) (p + q) = weightedAfter m p q x := by
  rw [value_weighted]
  by_cases hx : x ∈ offShells m p q
  · rw [Set.indicator_of_mem hx, weightedAfter, electron_eq_numer, smul_smul, shellWeight]
    congr 1
    have h2 := hx.2
    field_simp
  · rw [Set.indicator_of_notMem hx, weightedAfter]
    rcases not_offShells m p q hx with h | h <;> simp [h]

theorem inserted_eq (x : Loops 1) (i : Fin 4) :
    radiation (weightedTerms m p q x) p q i = weightedInserted m p q i x := by
  rw [radiation_weighted]
  by_cases hx : x ∈ offShells m p q
  · rw [Set.indicator_of_mem hx, weightedInserted, electron_eq_numer, electron_eq_numer,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, shellWeight]
    congr 1
    have h1 := hx.1
    have h2 := hx.2
    field_simp
  · rw [Set.indicator_of_notMem hx, weightedInserted]
    rcases not_offShells m p q hx with h | h <;> simp [h]

theorem continuous_den_apply (r : Four) : Continuous fun x : Loops 1 => den m r (x 0) :=
  (continuous_den m r).comp (continuous_apply 0)

theorem continuous_numer_apply (r : Four) :
    Continuous fun x : Loops 1 => numer m (r + -x 0) :=
  (continuous_numer m).comp (continuous_const.add (continuous_apply 0).neg)

theorem continuous_weightedBefore : Continuous (weightedBefore m p q) := by
  unfold weightedBefore
  exact ((continuous_den_apply m p).mul ((continuous_den_apply m (p + q)).pow 2)).smul
    (continuous_numer_apply m p)

theorem continuous_weightedAfter : Continuous (weightedAfter m p q) := by
  unfold weightedAfter
  exact (((continuous_den_apply m p).pow 2).mul (continuous_den_apply m (p + q))).smul
    (continuous_numer_apply m (p + q))

theorem continuous_weightedInserted (i : Fin 4) : Continuous (weightedInserted m p q i) := by
  unfold weightedInserted
  exact ((continuous_den_apply m p).mul (continuous_den_apply m (p + q))).smul
    (((continuous_numer_apply m (p + q)).mul continuous_const).mul (continuous_numer_apply m p))

/-- The line weighted by `shellWeight` and cut off to a compact set `B`. The set may meet
the shells. -/
def weightedBatch (B : Set (Loops 1)) (hB : IsCompact B) :
    Batch (volume : Measure (Loops 1)) q :=
  cutoffBatch B hB (weightedTerms m p q) (fun _ => p)
    (fun x _ => away_weighted m p q x)
    ((continuous_weightedBefore m p q).continuousOn.congr fun x _ => before_eq m p q x)
    ((continuous_weightedAfter m p q).continuousOn.congr fun x _ => after_eq m p q x)
    (fun i => (continuous_weightedInserted m p q i).continuousOn.congr fun x _ =>
      inserted_eq m p q x i)

/-- The batch `weightedBatch` has at most one term, the line weighted by `shellWeight`. -/
theorem weightedBatch_form (B : Set (Loops 1)) (hB : IsCompact B) (x : Loops 1) :
    (weightedBatch m p q B hB).terms x = [] ∨
      (weightedBatch m p q B hB).terms x =
        [⟨m, [(1, -x 0)], shellWeight m p q (x 0) • LinearMap.id⟩] := by
  show cut B (weightedTerms m p q) x = [] ∨ cut B (weightedTerms m p q) x = _
  unfold cut weightedTerms
  split_ifs <;> simp

end Weighted

/-- The point `(1, 0, 0, 0)`, on the shell of unit mass. -/
def shellPoint : Four := Pi.single 0 1

theorem norm_shellPoint : ‖shellPoint‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    by_cases h : i = 0 <;> simp [shellPoint, h]

theorem den_shellPoint (t : ℝ) : den 1 0 ((1 + t) • shellPoint) = -(t * (2 + t)) := by
  simp [den, shellPoint, QED.dot_expand]
  ring

theorem shellPoint_on_shell : den 1 0 shellPoint = 0 := by
  have h := den_shellPoint 0
  simpa using h

theorem trace_numer (r : Four) : Matrix.trace (numer 1 r) = 4 * Complex.I := by
  simp [numer, Matrix.trace_add, trace_slash, Matrix.trace_smul]
  ring

theorem numer_ne (r : Four) : numer 1 r ≠ 0 := by
  intro h
  have := trace_numer r
  rw [h, Matrix.trace_zero] at this
  simp at this

/-- **A batch need not vanish near the mass shell.** For unit mass and `p = q = 0` there is a
batch whose terms at each loop momentum are none or the single electron line weighted by
`shellWeight`, which vanishes only on the shell. At points arbitrarily close to a point of
the shell it has terms and a nonzero integrand. The proof cuts the line off to the closed
ball of radius `2` around zero, which contains the shell point `(1, 0, 0, 0)`. -/
theorem near_shell :
    ∃ b : Batch (volume : Measure (Loops 1)) (0 : Four), (∀ x, b.r x = 0) ∧
      (∀ x, b.terms x = [] ∨
        b.terms x = [⟨1, [(1, -x 0)], shellWeight 1 0 0 (x 0) • LinearMap.id⟩]) ∧
      ∃ k₀ : Four, den 1 0 k₀ = 0 ∧
        ∀ ε > 0, ∃ x : Loops 1, ‖x 0 - k₀‖ < ε ∧ b.terms x ≠ [] ∧
          value (b.terms x) (b.r x) ≠ 0 := by
  refine ⟨weightedBatch 1 0 0 (Metric.closedBall 0 2) (isCompact_closedBall 0 2), fun _ => rfl,
    weightedBatch_form 1 0 0 _ _, shellPoint, shellPoint_on_shell, fun ε hε => ?_⟩
  set t := min (ε / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (half_pos hε) one_half_pos
  have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  let x : Loops 1 := fun _ => (1 + t) • shellPoint
  have hx0 : x 0 = (1 + t) • shellPoint := rfl
  have hdiff : x 0 - shellPoint = t • shellPoint := by
    rw [hx0, add_smul, one_smul]
    abel
  have hnorm : ‖x 0 - shellPoint‖ ≤ t := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖shellPoint‖ ≤ t * 1 := mul_le_mul_of_nonneg_left norm_shellPoint ht0.le
      _ = t := mul_one t
  have hk : ‖(1 + t) • shellPoint‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (1 + t) * ‖shellPoint‖ ≤ (1 + t) * 1 :=
          mul_le_mul_of_nonneg_left norm_shellPoint (by linarith)
      _ ≤ 2 := by linarith
  have hball : x ∈ Metric.closedBall (0 : Loops 1) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ => hk
  have hden : den 1 0 (x 0) ≠ 0 := by
    rw [hx0, den_shellPoint]
    have : 0 < t * (2 + t) := mul_pos ht0 (by linarith)
    exact ne_of_lt (by linarith)
  have hden' : den 1 (0 + 0) (x 0) ≠ 0 := by simpa using hden
  have hoff : x ∈ offShells 1 0 0 := ⟨hden, hden'⟩
  refine ⟨x, hnorm.trans_lt htε, ?_, ?_⟩
  · change cut (Metric.closedBall 0 2) (weightedTerms 1 0 0) x ≠ []
    simp [cut, hball, weightedTerms, hoff]
  · change value (cut (Metric.closedBall 0 2) (weightedTerms 1 0 0) x) 0 ≠ 0
    rw [value_cut_const, Set.indicator_of_mem hball, before_eq, weightedBefore]
    exact smul_ne_zero (mul_ne_zero hden (pow_ne_zero 2 hden')) (numer_ne _)

end
end Theory.WardTakahashi.Shell
