import math.BMNDiagramCoefficient

/-!
# Determining the dressing coefficient without a scattering input
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology BES

def parameter := -2+3*zetaSum 3-period 0 0

theorem diagrams : Fits (4*zetaSum 3) parameter := by
  obtain ⟨a,b⟩ := both_limits
  refine ⟨?_,?_⟩
  · convert! residue_limit (subA_cubic a) using 2
    unfold exchangeA parameter
    ring
  · convert! residue_limit (subB_cubic a b) using 2
    unfold exchangeB parameter
    ring

theorem fits_iff (β δ : ℝ) : Fits β δ ↔ β=4*zetaSum 3 ∧ δ=parameter := by
  constructor
  · rintro ⟨a,b⟩
    have u := tendsto_nhds_unique a diagrams.1
    have v := tendsto_nhds_unique b diagrams.2
    unfold exchangeA at u
    unfold exchangeB at v
    constructor <;> linarith
  rintro ⟨rfl,rfl⟩
  exact diagrams

def beta := limUnder (𝓝[>] 0) extracted

theorem beta_eq : beta = 4*zetaSum 3 := extracted_limit.limUnder_eq

theorem determined (β : ℝ) : (∃ δ, Fits β δ) ↔ β = beta := by
  simp [fits_iff,beta_eq]

end
end Theory.PlaneWave.Diagram
