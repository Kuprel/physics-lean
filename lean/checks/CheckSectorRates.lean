import checks.CheckSectorShort
import math.ChargeSingularity

/-!
# The bottom of the phase rates equals the averaged rate

The singularity prevents an empty positive spectrum even at a
character of zero probability. The rate is an upper semicontinuous
function on the compact character space.
-/
namespace WilsonPublicCheck.Sector
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay MassLaplace Stress
variable {m : ℝ} {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

variable (A : Phases M.hierarchy) (j : M.hierarchy.Character)
open Charge (axisPair axis_mixture energy_pair axis_order labels)
open Trace (points)

theorem varies : Varies (axisPair (energy A) j) :=
  varies_of_short (Charge.axis_positive _ _ M.properties.1 A)
    (by decide : (8:ℕ) ≠ 0) M.amplitude_positive (phase_uv M A j)

def rate := dropRate (axisPair (energy A) j)

theorem rate_limit :
    Tendsto (localRate (axisPair (energy A) j)) atTop (𝓝 (rate M A j)) :=
  (varies M A j).tends

theorem rate_iff :
    m ≤ rate M A j ↔ Antitone (scaledDrop m (axisPair (energy A) j)) :=
  (varies M A j).iff

theorem rate_nonneg : 0 ≤ rate M A j :=
  (rate_iff M A j).mpr (anti_zero (varies M A j).law)

theorem rate_bound :
    m ≤ M.energyRate ↔ ∀ i, m ≤ rate M A i := by
  simp_rw [rate_iff]
  exact Charge.phase_test M A

theorem bottom : M.energyRate = ⨅ i, rate M A i := by
  have : Nonempty M.hierarchy.Character := ⟨M.hierarchy.selected⟩
  refine le_antisymm (le_ciInf ((rate_bound M A).mp le_rfl)) ((rate_bound M A).mpr ?_)
  exact fun i => ciInf_le ⟨0,by rintro _ ⟨k,rfl⟩; exact rate_nonneg M A k⟩ i

theorem late_continuous (n : ℕ) :
    Continuous (fun i => rawDrop (axisPair (energy A) i) n) :=
  (Charge.axis_continuous _ M.properties.1 (by positivity)).sub
    (Charge.axis_continuous _ M.properties.1 (by positivity))

theorem local_continuous (n : ℕ) :
    Continuous (fun i => localRate (axisPair (energy A) i) n) :=
  ((late_continuous M A n).div (late_continuous M A (n+1))
    (fun i => ((varies M A i).pos _).ne')).log fun i =>
      (div_pos ((varies M A i).pos _) ((varies M A i).pos _)).ne'

theorem upper : UpperSemicontinuous (rate M A) := by
  apply upperSemicontinuous_ciInf (f:=fun n i => localRate (axisPair (energy A) i) n)
  · exact fun i => (varies M A i).bound
  exact fun n => (local_continuous M A n).upperSemicontinuous

theorem field_iff :
    m ≤ rate M A j ↔ Charge.excludes (choose A j) m :=
  (rate_iff M A j).trans (phase_iff A j M.properties.1).symm

theorem gap : Disjoint (TokenWords.levels (Charge.phase A j)) (Ioo 0 (rate M A j/2)) :=
  phase_lower A j M.properties.1 ((rate_iff M A j).mp le_rfl)

theorem reaches (b : rate M A j < m) :
    ∃ e ∈ TokenWords.levels (Charge.phase A j), 0 < e ∧ e < m := by
  by_contra! v
  exact b.not_ge ((rate_iff M A j).mpr (phase_upper A j M.properties.1
    (disjoint_left.mpr fun x k h => h.2.not_ge (v x k h.1))))

end
end WilsonPublicCheck.Sector

#print axioms WilsonPublicCheck.Sector.varies
#print axioms WilsonPublicCheck.Sector.rate
#print axioms WilsonPublicCheck.Sector.rate_limit
#print axioms WilsonPublicCheck.Sector.rate_iff
#print axioms WilsonPublicCheck.Sector.rate_nonneg
#print axioms WilsonPublicCheck.Sector.rate_bound
#print axioms WilsonPublicCheck.Sector.bottom
#print axioms WilsonPublicCheck.Sector.late_continuous
#print axioms WilsonPublicCheck.Sector.local_continuous
#print axioms WilsonPublicCheck.Sector.upper
#print axioms WilsonPublicCheck.Sector.field_iff
#print axioms WilsonPublicCheck.Sector.gap
#print axioms WilsonPublicCheck.Sector.reaches
