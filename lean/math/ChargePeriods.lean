import math.ArrayReadings
import math.FamilyReadings

/-!
# Two contrasts on a minimal multiplet list

The two flat array contrasts give the quantized list in any order.
All its hypercharges have denominator dividing six. Consequently every
phase returns at the same area, and every regulated anomaly scan cancels.
Neither conclusion requires a separate calibration on this class of lists.
-/

namespace Theory.ChargePeriods
noncomputable section
open Charges ChargeTests ChiralMeasure ChiralArrays AnomalyTraces PolarizationRates

variable {l s : List Kind} {A B : ArrayProbe} {m : ℕ}

theorem flat_perm (p : l.Perm s) (P : ArrayProbe) (u : ℝ) : flat P l u ↔ flat P s u := by
  rw [flat_iff,flat_iff]
  unfold anomaly
  rw [(p.map _).sum_eq]

theorem repeat_perm (p : l.Perm s) (m : ℕ) : (copies m l).Perm (copies m s) := by
  unfold copies
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ,List.flatten_cons]
    exact p.append ih

/-- No bounds on the baselines of the two arrays are used. -/
theorem classify (shape : ∃ q e, l.Perm (family q e)) (hm : 0 < m)
    (first : flat A (copies m l) 0) (second : flat B (copies m l) 1) :
    l.Perm (family (2/3) (-1)) := by
  obtain ⟨q,e,p⟩ := shape
  have measured := (PolarizationRates.family_iff A B hm q e).mp
    ⟨(flat_perm (repeat_perm p m) A 0).mp first,(flat_perm (repeat_perm p m) B 1).mp second⟩
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp measured
  exact p

/-- The period test on a single real charge is exactly an integrality test. -/
theorem period_iff (q : ℝ) (m : ℕ) :
    rotation q (2 * Real.pi * area m) = 1 ↔ integral m q := by
  refine ⟨integral_of_period,?_⟩
  rintro ⟨z,hz⟩
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨z,?_⟩
  have h := congrArg Complex.ofReal hz
  push_cast at h ⊢
  rw [← h]
  ring

theorem sixths (p : l.Perm (family (2/3) (-1))) (k) (hk : k ∈ l) : integral 5 k.Y := by
  have mem := p.mem_iff.mp hk
  simp [family] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,by norm_num [area,down]⟩
  · exact ⟨4,by norm_num [area]⟩
  · exact ⟨-2,by norm_num [area,down]⟩
  · exact ⟨-3,by norm_num [area,neutrino]⟩
  · exact ⟨-6,by norm_num [area]⟩

theorem return_at_six (p : l.Perm (family (2/3) (-1))) (k) (hk : k ∈ l) :
    ArrayReadings.dark (rotation k.Y (2 * Real.pi * area 5)) = 0 :=
  (ArrayReadings.ref _).mpr ((period_iff _ _).mpr (sixths p k hk))

theorem cancel (p : l.Perm (family (2/3) (-1))) : Cancel l := by
  intro a b u t g
  have h := (family_cancel _ _).mpr ⟨rfl,rfl⟩ a b u t g
  unfold anomaly at h ⊢
  rwa [(p.map _).sum_eq]

/-- The three settings of a particular apparatus are included in this
conclusion for arbitrary cutoffs, backgrounds and scan parameters. -/
theorem all_scans (p : l.Perm (family (2/3) (-1))) (R : Regulator)
    (D : ChiralRegulator.Background) (a b t : ℝ) : ArrayReadings.scan R D l a b t :=
  ArrayReadings.scan_of_cancel (cancel p) R D a b t

theorem one_copy (p : ∃ q e, l.Perm (family q e)) (first : flat A l 0) (second : flat B l 1) :
    l.Perm (family (2/3) (-1)) :=
  classify (A := A) (B := B) p (m := 1) zero_lt_one
    (by simpa [copies] using first) (by simpa [copies] using second)

theorem repeated_periods (hm : 0 < m) {q e : ℝ}
    (first : flat A (copies m (family q e)) 0) (second : flat B (copies m (family q e)) 1) :
    ∀ k ∈ copies m (family q e), ∃ n, rotation k.Y (2 * Real.pi * area n) = 1 := by
  have p := classify (l := family q e) ⟨q,e,List.Perm.refl _⟩ hm first second
  intro k hk
  obtain ⟨v,hv,hk⟩ := List.mem_flatten.mp hk
  have ve : v = family q e := (List.mem_replicate.mp hv).2
  subst v
  exact ⟨5,(period_iff _ _).mpr (sixths p k hk)⟩

/-- For arbitrary allowed lists, two diagonal coefficients and three
regulated scans characterize cancellation. This is a test on data,
without any assertion that a given population passes it. -/
theorem scans_iff (hl : Allowed l) (h₀ : anomaly l 0 0 0 1 0 = 0)
    (h₁ : anomaly l 0 0 1 1 0 = 0) (R : Regulator) (D : ChiralRegulator.Background)
    (hi : ChiralRegulator.index D ≠ 0) :
    (ArrayReadings.scan R MeasureWard.flat l 1 1 0 ∧
      ArrayReadings.scan R MeasureWard.flat l 1 0 1 ∧ ArrayReadings.scan R D l 0 0 1) ↔
    Cancel l := by
  refine ⟨?_,fun h => ⟨ArrayReadings.scan_of_cancel h _ _ _ _ _,
    ArrayReadings.scan_of_cancel h _ _ _ _ _,ArrayReadings.scan_of_cancel h _ _ _ _ _⟩⟩
  rintro ⟨c,s,g⟩
  have pc : anomaly l 1 1 0 0 0 = 0 := by
    simpa [MeasureWard.flat,ChiralRegulator.index] using ArrayReadings.coefficient c
  have pure (a b u : ℝ) : anomaly l a b u 0 0 = 0 := by rw [ArrayReadings.pure_colour,pc,mul_zero]
  have hs : anomaly l 1 0 0 1 0 = 0 := by
    simpa [MeasureWard.flat,ChiralRegulator.index] using ArrayReadings.coefficient s
  have hg := ArrayReadings.coefficient g
  rw [polynomial l hl, pure] at hs hg h₀ h₁
  apply (cancel_iff l hl).mpr
  refine ⟨pure,by linarith,by linarith,?_,by linarith⟩
  exact (mul_eq_zero.mp (show ChiralRegulator.index D * gravitySum l = 0 by
    linarith)).resolve_left hi

/-- Both flat contrasts can hold outside the minimal-family class even
when some charge has no integer return period. -/
theorem contrasts_alone_insufficient :
    ∃ l : List Kind, TorusReadings.Paired rest rest l ∧
      ¬ ∀ k ∈ l, ∃ m, ArrayReadings.dark (rotation k.Y (2 * Real.pi * area m)) = 0 := by
  obtain ⟨paired,_,noFlux,_⟩ := irrational_test
  refine ⟨irrationalList,paired,fun h => noFlux ?_⟩
  refine (flux_of_periods paired ?_).1
  intro k hk
  obtain ⟨m,zero⟩ := h k hk
  exact ⟨m,(ArrayReadings.ref _).mp zero⟩

end
end Theory.ChargePeriods

namespace Theory.ArrayReadings
open Charges AnomalyTraces ChiralMeasure PolarizationRates ChargeTests
variable {A B : ArrayProbe}

theorem flux_family {m : ℕ} (hm : 0 < m) {q r : ℝ}
    (pickup : TorusReadings.Paired A B (copies m (family q r))) :
    Consistent (family q r) := by
  obtain ⟨a,b⟩ := ChiralArrays.flux_of_periods pickup
    (ChargePeriods.repeated_periods hm pickup.first pickup.second)
  exact FluxPump.gauge_anomaly_cancellation hm a b

end Theory.ArrayReadings
