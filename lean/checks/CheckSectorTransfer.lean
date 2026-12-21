import checks.CheckSectorFamily
import checks.CheckGapMixture
import checks.CheckTokenTranslations

/-!
# The exact meaning of positive averaged decay across all phases

The charge theorem works in each given phase with its own Hilbert space.
There is no lower bound assumption on singleton probabilities.
-/
namespace WilsonPublicCheck.Sector
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Charge (phase)
open Trace (complexify complexify_eq)
variable (P : Phases T) (i : T.Character)

open ChargeDecay MassLaplace Stress
variable {m : ℝ} {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem levels (h : T.Reconstructed) :
    operatorEnergies (choose P i) = TokenWords.levels (phase P i) :=
  generator_spectrum (reconstructed P i h)

theorem phase_iff (h : T.Reconstructed) :
    Charge.excludes (choose P i) m ↔ Antitone (scaledDrop m (Charge.axisPair (energy P) i)) := by
  have q := reconstructed P i h
  let A := family P i h
  constructor
  · intro e
    exact Charge.sample_limit (energy A) A q ((Charge.sample_iff q A).mp e)
  intro b
  apply Charge.of_real_tests
  intro f
  have r := Charge.smear_gap (energy A) A q b f
  unfold Insertion.law Insertion.state at r
  rw [Charge.energy_label] at r
  exact r

theorem phase_upper (h : T.Reconstructed)
    (a : Disjoint (TokenWords.levels (phase P i)) (Ioo 0 m)) :
    Antitone (scaledDrop m (Charge.axisPair (energy P) i)) := by
  apply (phase_iff P i h).mp
  intro f
  by_contra k
  obtain ⟨x,e,r⟩ := Measure.nonempty_inter_support_of_pos (pos_of_ne_zero k)
  exact Set.disjoint_left.mp a (support_subset (choose P i) _ r) e

theorem phase_lower (h : T.Reconstructed)
    (a : Antitone (scaledDrop m (Charge.axisPair (energy P) i))) :
    Disjoint (TokenWords.levels (phase P i)) (Ioo 0 (m/2)) := by
  rw [← levels P i h]
  exact Charge.transfer (reconstructed P i h) (family P i h) ((phase_iff P i h).mpr a)

def Uniform (P : Phases T) (m : ℝ) :=
  ∀ i, Disjoint (TokenWords.levels (phase P i)) (Ioo 0 m)

variable (A : Phases M.hierarchy)

theorem all_phases : Uniform A (M.energyRate/2) :=
  fun j => phase_lower A j M.properties.1 ((Charge.phase_test M A).mp le_rfl j)

theorem rate_of_all (q : Uniform A m) : m ≤ M.energyRate :=
  (Charge.phase_test M A).mpr (fun j => phase_upper A j M.properties.1 (q j))

theorem uniform_iff : (∃ b, 0 < b ∧ Uniform A b) ↔ 0 < M.energyRate :=
  ⟨fun ⟨_,a,q⟩ => a.trans_le (rate_of_all M A q),
    fun p => ⟨_,half_pos p,all_phases M A⟩⟩

theorem small_energy (q : M.energyRate < m) :
    ∃ j, ∃ e ∈ TokenWords.levels (phase A j), 0 < e ∧ e < m := by
  by_contra! n
  exact q.not_ge (rate_of_all M A fun j => disjoint_left.mpr fun e k v => v.2.not_ge (n j e k v.1))

end
end WilsonPublicCheck.Sector

#print axioms WilsonPublicCheck.Sector.levels
#print axioms WilsonPublicCheck.Sector.phase_iff
#print axioms WilsonPublicCheck.Sector.phase_upper
#print axioms WilsonPublicCheck.Sector.phase_lower
#print axioms WilsonPublicCheck.Sector.Uniform
#print axioms WilsonPublicCheck.Sector.all_phases
#print axioms WilsonPublicCheck.Sector.rate_of_all
#print axioms WilsonPublicCheck.Sector.uniform_iff
#print axioms WilsonPublicCheck.Sector.small_energy
