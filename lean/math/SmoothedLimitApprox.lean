import math.SmoothedLimitWords

/-!
# Approximation by slice words, uniformly over all quantum systems

A vector attached to every cyclic system is approximable when, for each tolerance,
one finite superposition of slice words, chosen without knowing the system, is
within that tolerance in every system. One time-averaged insertion of the source
after a free evolution is approximable. The evolution alone need not be.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary WightmanDomain SpatialSource MeasureTheory Polynomial
open scoped InnerProductSpace

/-- A cyclic system with continuous probes, packaged with its Hilbert space. -/
structure System (X : Type) [TopologicalSpace X] where
  E : Type
  [nag : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [cpl : CompleteSpace E]
  M : Sample X E
  cyclic : M.Cyclic
  cont : Continuous M.A

attribute [instance] System.nag System.ips System.cpl

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]

/-- A vector attached to every model is uniformly approximable by slice words. -/
def Approx (J : Source X) (v : (Q : System X) → Q.E) : Prop :=
  ∀ ε > 0, ∃ p : Words (Option ℝ), ∀ Q : System X, ‖v Q - Q.M.svector J p‖ ≤ ε

theorem approx_svector (J : Source X) (p : Words (Option ℝ)) :
    Approx J (fun Q => Q.M.svector J p) :=
  fun _ hε => ⟨p, fun _ => by simp [hε.le]⟩

theorem approx_zero (J : Source X) : Approx J (fun Q => (0 : Q.E)) := by
  simpa using approx_svector J 0

variable {J : Source X}

theorem Approx.add {v w : (Q : System X) → Q.E} (hv : Approx J v) (hw : Approx J w) :
    Approx J (fun Q => v Q + w Q) := by
  intro ε hε
  obtain ⟨p, hp⟩ := hv (ε/2) (half_pos hε)
  obtain ⟨q, hq⟩ := hw (ε/2) (half_pos hε)
  refine ⟨p + q, fun Q => ?_⟩
  rw [map_add]
  calc ‖v Q + w Q - (Q.M.svector J p + Q.M.svector J q)‖
      = ‖(v Q - Q.M.svector J p) + (w Q - Q.M.svector J q)‖ := by congr 1; abel
    _ ≤ ε/2 + ε/2 := (norm_add_le _ _).trans (add_le_add (hp Q) (hq Q))
    _ = ε := add_halves ε

theorem Approx.smul {v : (Q : System X) → Q.E} (c : ℂ) (hv : Approx J v) :
    Approx J (fun Q => c • v Q) := by
  intro ε hε
  obtain ⟨p, hp⟩ := hv (ε/(‖c‖+1)) (by positivity)
  refine ⟨c • p, fun Q => ?_⟩
  rw [map_smul, ← smul_sub, norm_smul]
  calc ‖c‖ * ‖v Q - Q.M.svector J p‖ ≤ ‖c‖ * (ε/(‖c‖+1)) :=
        mul_le_mul_of_nonneg_left (hp Q) (norm_nonneg _)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg c]

theorem Approx.sum {ι : Type*} (s : Finset ι) {v : ι → (Q : System X) → Q.E}
    (h : ∀ i ∈ s, Approx J (v i)) : Approx J (fun Q => ∑ i ∈ s, v i Q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_zero J
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Uniform limits of approximable vectors are approximable. -/
theorem approx_of_near {v : (Q : System X) → Q.E}
    (h : ∀ ε > 0, ∃ w, Approx J w ∧ ∀ Q, ‖v Q - w Q‖ ≤ ε) : Approx J v := by
  intro ε hε
  obtain ⟨w, hw, d⟩ := h (ε/2) (half_pos hε)
  obtain ⟨p, hp⟩ := hw (ε/2) (half_pos hε)
  refine ⟨p, fun Q => ?_⟩
  calc ‖v Q - Q.M.svector J p‖ = ‖(v Q - w Q) + (w Q - Q.M.svector J p)‖ := by congr 1; abel
    _ ≤ ε/2 + ε/2 := (norm_add_le _ _).trans (add_le_add (d Q) (hp Q))
    _ = ε := add_halves ε

theorem frac_le {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : x * (ε / (2 * (x + 1))) ≤ ε / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

theorem frac_pos {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : 0 < ε / (2 * (x + 1)) :=
  div_pos hε (by linarith)

theorem bandPhase_zero (τ : ℝ) : bandPhase τ 0 = 0 := by
  have h := phase_eq 0 (-τ)
  rw [neg_neg] at h
  rw [h]
  simp

theorem band_mul_le (f : ComplexBand) : ‖lift coord * f * lift coord‖ ≤ ‖f‖ := by
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) coord_norm).trans ?_
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg f) coord_norm)

variable [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]

/-- One insertion of a source slice after a free evolution, averaged over a time
interval, is approximable by slice words in every system at once. -/
theorem atom (p : Words (Option ℝ)) (c d u τ : ℝ) :
    Approx J (fun Q => Q.M.cc (average c d)
      (smear J Q.M.A u ((Sample.time Q.cyclic).U τ (Q.M.svector J p)))) := by
  intro ε hε
  have hP := packetWeight_nonneg J p
  have hC := slab_nonneg J u
  set P := packetWeight J p
  set C := slab J u
  set L := |d - c|
  have hL : 0 ≤ L := abs_nonneg _
  have hLCP : 0 ≤ L * C * P := mul_nonneg (mul_nonneg hL hC) hP
  set e₂ := ε / (2 * (L * C * P + 1))
  have he₂ : 0 < e₂ := frac_pos hLCP hε
  obtain ⟨r, hr⟩ := vanishing_approx (bandPhase τ) (bandPhase_zero τ) 2 he₂
  set B := ‖poly r‖
  have hB : 0 ≤ B := norm_nonneg _
  have hCBP : 0 ≤ C * B * P := mul_nonneg (mul_nonneg hC hB) hP
  set e₁ := ε / (2 * (C * B * P + 1))
  have he₁ : 0 < e₁ := frac_pos hCBP hε
  obtain ⟨q, hq⟩ := vanishing_approx (average c d) (average_zero c d) 1 he₁
  refine ⟨aeval (prepend none : Module.End ℂ (Words (Option ℝ))) q
    (prepend (some u) (aeval (prepend none : Module.End ℂ (Words (Option ℝ))) r p)), fun Q => ?_⟩
  let M := Q.M
  let m := Q.cyclic
  let y := M.spreVector J p
  have hy : ‖y‖ ≤ P := M.spreVector_le J p
  have hg : M.svector J p = M.T y := M.svector_pre J p
  let a := M.cc (lift coord * poly r * lift coord) y
  have target : M.svector J (aeval (prepend none : Module.End ℂ (Words (Option ℝ))) q
      (prepend (some u) (aeval (prepend none : Module.End ℂ (Words (Option ℝ))) r p))) =
      M.cc (poly q * lift coord) (smear J M.A u a) := by
    rw [M.svector_poly, M.svector_prepend, M.svector_poly, hg]
    simp only [a, map_mul, mul_apply_eq_comp, M.cc_coord]
    rfl
  have phase : (Sample.time m).U τ (M.svector J p) = M.cc (bandPhase τ) y := by
    rw [hg]
    exact Sample.bandPhase_apply m τ y
  change ‖M.cc (average c d) (smear J M.A u ((Sample.time m).U τ (M.svector J p))) -
    M.svector J _‖ ≤ ε
  rw [target, phase]
  have e1 : ‖M.cc (bandPhase τ) y - a‖ ≤ e₂ * P := by
    show ‖M.cc (bandPhase τ) y - M.cc (lift coord * poly r * lift coord) y‖ ≤ e₂ * P
    rw [← sub_apply, ← map_sub]
    refine ((M.cc _).le_opNorm y).trans (mul_le_mul ((M.cc_bound _).trans ?_) hy (norm_nonneg _)
      he₂.le)
    have k : lift coord * poly r * lift coord = poly r * lift coord ^ 2 := by ring
    rw [k]
    exact hr
  have ha : ‖a‖ ≤ B * P :=
    ((M.cc _).le_opNorm y).trans (mul_le_mul ((M.cc_bound _).trans (band_mul_le (poly r))) hy
      (norm_nonneg _) hB)
  have avg (z : Q.E) : ‖M.cc (average c d) z‖ ≤ L * ‖z‖ := by
    rw [Sample.average_time m]
    exact Sample.timeAverage_bound m c d z
  have first : ‖M.cc (average c d) (smear J M.A u (M.cc (bandPhase τ) y)) -
      M.cc (average c d) (smear J M.A u a)‖ ≤ L * C * (e₂ * P) := by
    rw [← map_sub, ← map_sub]
    refine (avg _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((M.smear_apply_le J u _).trans
      (mul_le_mul_of_nonneg_left e1 hC)) hL
  have second : ‖M.cc (average c d) (smear J M.A u a) -
      M.cc (poly q * lift coord) (smear J M.A u a)‖ ≤ e₁ * (C * (B * P)) := by
    rw [← sub_apply, ← map_sub]
    refine ((M.cc _).le_opNorm _).trans (mul_le_mul ((M.cc_bound _).trans ?_)
      ((M.smear_apply_le J u a).trans (mul_le_mul_of_nonneg_left ha hC)) (norm_nonneg _)
      he₁.le)
    simpa using hq
  calc ‖M.cc (average c d) (smear J M.A u (M.cc (bandPhase τ) y)) -
        M.cc (poly q * lift coord) (smear J M.A u a)‖
      ≤ ‖M.cc (average c d) (smear J M.A u (M.cc (bandPhase τ) y)) -
          M.cc (average c d) (smear J M.A u a)‖ +
        ‖M.cc (average c d) (smear J M.A u a) -
          M.cc (poly q * lift coord) (smear J M.A u a)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * C * (e₂ * P) + e₁ * (C * (B * P)) := add_le_add first second
    _ = (L * C * P) * e₂ + (C * B * P) * e₁ := by ring
    _ ≤ ε/2 + ε/2 := add_le_add (frac_le hLCP hε) (frac_le hCBP hε)
    _ = ε := add_halves ε

end
end Theory.EuclideanWord
