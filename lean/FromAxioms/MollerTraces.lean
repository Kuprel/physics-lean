import FromAxioms.ElectronInterference
import FromAxioms.ElectronCM

/-!
# Møller spin traces in Mandelstam invariants

Both transfers are spacelike away from the two beam directions.
The interference changes sign at threshold relative to high energy.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset
open Optical Real Set Filter Topology MeasureTheory

def diagonal (m s t u : ℝ) := (s-2*m^2)^2 + (u-2*m^2)^2 + 4*m^2*t
def mixed (m s : ℝ) := s^2-8*m^2*s+12*m^4

variable {m E z : ℝ}

theorem spin_traces (hm : 0 < m) (hE : 2*m < E) (hz : z ∈ Icc (-1:ℝ) 1) :
    let r := radius m E
    let t := exchange r z
    let u := exchange r (-z)
    let a := incoming₁ E r
    let b := incoming₂ E r
    let c := final₁ E r z
    let d := final₂ E r z
    parallelTrace a b c d m = ((8*diagonal m (E^2) t u : ℝ) : ℂ) ∧
    parallelTrace a b d c m = ((8*diagonal m (E^2) u t : ℝ) : ℂ) ∧
    interference a b c d m = ((-8*mixed m (E^2) : ℝ) : ℂ) := by
  obtain ⟨hab,hcd,hca,hdb,had,hcb⟩ := elastic_products hz E (radius m E)
  dsimp only
  rw [parallel_value,parallel_value,interference_value,
    sym (final₂ E _ z) (final₁ E _ z),sym (incoming₁ E _) (final₁ E _ z),
    sym (final₂ E _ z) (incoming₁ E _),hcd,hdb,hcb,hca,had,hab]
  simp only [diagonal,exchange,mixed,radius_sq hm hE]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> ring

theorem off_poles (hm : 0 < m) (hE : 2*m < E) (hz : z ∈ Ioo (-1:ℝ) 1) :
    exchange (radius m E) z < 0 ∧ exchange (radius m E) (-z) < 0 := by
  have hr := above hm hE
  rw [exchange,exchange,radius_sq hm hE]
  exact ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith [hz.2]),
    mul_neg_of_neg_of_pos (by linarith) (by linarith [hz.1])⟩

/-- The direct and exchange squares, minus twice the interference.
The four initial spin configurations have equal weight. -/
def spinAverage (α m E z : ℝ) :=
  let r := radius m E
  let t := exchange r z
  let u := exchange r (-z)
  let a := incoming₁ E r
  let b := incoming₂ E r
  let c := final₁ E r z
  let d := final₂ E r z
  (4*π*α)^2/4 * ((parallelTrace a b c d m).re/t^2 +
    (parallelTrace a b d c m).re/u^2 - 2*(interference a b c d m).re/(t*u))

def mollerFactor (m s t u : ℝ) :=
  diagonal m s t u/t^2 + diagonal m s u t/u^2 + 2*mixed m s/(t*u)

theorem spin_average (hm : 0 < m) (hE : 2*m < E) (hz : z ∈ Ioo (-1:ℝ) 1) (α : ℝ) :
    spinAverage α m E z = 2*(4*π*α)^2 * mollerFactor m (E^2)
      (exchange (radius m E) z) (exchange (radius m E) (-z)) := by
  obtain ⟨ht,hu,hx⟩ := spin_traces hm hE (Ioo_subset_Icc_self hz)
  simp only [spinAverage,ht,hu,hx,Complex.ofReal_re,mollerFactor]
  ring


end
end FromAxioms.LeptonScattering
