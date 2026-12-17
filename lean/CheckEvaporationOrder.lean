import FromAxioms.EvaporationVerdict

/-!
# The order can change the verdict

A flag is set at time t = n. The radiation is the identity channel
throughout. The flag is assigned zero cost and designated as a remnant.
This checks the quantifiers on the limits, without a gravitational model.
-/

namespace EvaporationDelay
open Filter FromAxioms.EvaporationOrder FromAxioms.EvaporationTests
  FromAxioms.EvaporationEndpoint FromAxioms.EvaporationRecords
open scoped Topology InnerProductSpace
noncomputable section

def delay (z : Sample) : Emission ℂ ℂ Unit where
  empty := if z.2 < z.1 then LinearMap.id else 0
  branch := fun _ => if z.2 < z.1 then 0 else LinearMap.id
  cost := fun _ => 0
  nonneg _ := le_rfl
  remnants := Finset.univ
  balance ψ := by by_cases h : z.2 < z.1 <;> simp [h]

def clock (_ : ℝ) := LinearIsometryEquiv.refl ℂ ℂ
def out (ψ χ x y : ℂ) := ⟪x, ψ⟫_ℂ * ⟪χ, y⟫_ℂ

theorem radiation (z : Sample) : (delay z).radiation = out := by
  funext ψ χ x y
  by_cases h : z.2 < z.1 <;> simp [Emission.radiation, Emission.clean, delay, h, out]

theorem fixed_time (t : ℝ) (ψ : ℂ) :
    Tendsto (fun n : ℕ => (delay (n,t)).remnant ψ) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop t] with n hn
  simp [Emission.remnant, delay, hn]

theorem fixed_cutoff (n : ℕ) (ψ : ℂ) :
    Tendsto (fun t : ℝ => (delay (n,t)).remnant ψ) atTop (𝓝 (‖ψ‖ ^ 2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
  simp [Emission.remnant, delay, not_lt.mpr ht]

theorem clock_kernel : Scatters clock clock (fun _ => 0) out :=
  ⟨fun _ _ => rfl, LinearIsometry.id, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem kernel_limit {α : Type} (L : Filter α) (p : α → Sample) :
    MatrixLimit L (fun n => (delay (p n)).radiation) out := by
  intro ψ χ x y
  simp_rw [radiation]
  exact tendsto_const_nhds

variable {ι : Type} (b : HilbertBasis ι ℂ ℂ)

private theorem controlled {α : Type} {L : Filter α} [L.NeBot] (p : α → Sample) (r : ℂ → ℝ)
    (hr : ∀ ψ, Tendsto (fun n => (delay (p n)).remnant ψ) L (𝓝 (r ψ))) :
    Tracked b L (fun n => delay (p n)) := by
  have h := kernel_limit L p
  exact ⟨fun ψ χ x y => (h ψ χ x y).cauchy_map, fun ψ _ => (hr ψ).cauchy_map,
    (trace_windows b h).mp (necessary b clock clock _ _ clock_kernel).1⟩

theorem both_inner : FirstStage (I := fun _ => Unit) b .cutoffFirst delay ∧
    FirstStage (I := fun _ => Unit) b .lateFirst delay :=
  ⟨fun t _ => controlled b (fun n => (n,t)) (fun _ => 0) (fixed_time t),
    fun n => controlled b (fun t => (n,t)) (fun ψ => ‖ψ‖ ^ 2) (fixed_cutoff n)⟩

theorem cutoff_first (ψ : ℂ) :
    Tendsto (fun z => (delay z).remnant ψ) Procedure.cutoffFirst.tail (𝓝 0) :=
  (cutoff_then_time (g := fun _ => 0) (fun t _ => fixed_time t ψ)).mpr tendsto_const_nhds

theorem late_first (ψ : ℂ) :
    Tendsto (fun z => (delay z).remnant ψ) Procedure.lateFirst.tail (𝓝 (‖ψ‖ ^ 2)) :=
  (time_then_cutoff (g := fun _ => ‖ψ‖ ^ 2) (fun n => fixed_cutoff n ψ)).mpr tendsto_const_nhds

theorem both_outer : Tracked b Procedure.cutoffFirst.tail delay ∧
    Tracked b Procedure.lateFirst.tail delay :=
  ⟨controlled b id (fun _ => 0) cutoff_first, controlled b id (fun ψ => ‖ψ‖ ^ 2) late_first⟩

theorem verdicts : Recovers Procedure.cutoffFirst.tail delay clock clock ∧
    ¬ Recovers Procedure.lateFirst.tail delay clock clock := by
  constructor
  · exact (recovers_iff_endpoint clock clock (kernel_limit Procedure.cutoffFirst.tail id)
      (fun ψ _ => cutoff_first ψ)).mpr clock_kernel
  · intro h
    have hh := tendsto_nhds_unique (late_first 1) (h.1 1 norm_one)
    simp at hh

/-- The wrong order cannot certify agreement with the continuum,
despite retaining the trace and having both its limits. -/
theorem certified_order :
    Certified (J := fun _ => Unit) b Procedure.cutoffFirst delay ∧
    ¬ Certified (J := fun _ => Unit) b Procedure.lateFirst delay := by
  refine ⟨certify_first (J := fun _ => Unit) (both_inner b).1 (both_outer b).1, ?_⟩
  intro h
  have h₀ := tendsto_nhds_unique (h.remnant_first 1 norm_one) (cutoff_first 1)
  have h₁ := tendsto_nhds_unique (h.final.remnant_limit 1 norm_one) (late_first 1)
  simp [h₀] at h₁

theorem no_joint : ¬ ∃ c, Tendsto (fun z => (delay z).remnant 1) Procedure.joint.tail (𝓝 c) := by
  rintro ⟨c, h⟩
  have h₀ := tendsto_nhds_unique (Procedure.cutoffFirst.of_joint h) (cutoff_first 1)
  have h₁ := tendsto_nhds_unique (Procedure.lateFirst.of_joint h) (late_first 1)
  simp [h₀] at h₁

end
end EvaporationDelay

#print axioms EvaporationDelay.both_inner
#print axioms EvaporationDelay.both_outer
#print axioms EvaporationDelay.verdicts
#print axioms EvaporationDelay.no_joint
#print axioms EvaporationDelay.certified_order
