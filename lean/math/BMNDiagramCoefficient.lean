import math.BMNDiagramSubtraction
import math.BMNDiagramFinite

/-!
# Determining the dressing coefficient without a scattering input
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology BES

/-- Two maximal exchanges in the four-loop Hamiltonian, Table 1 of
arXiv:0705.0321. The unphysical basis parameter δ is left free. -/
def exchangeA (β δ : ℝ) := -12-2*β-4*δ
def exchangeB (δ : ℝ) := 18+4*δ

def diagramA := residue (subA (master 0))
def diagramB := residue (subB (master 0) (master 1))

def Fits (β δ : ℝ) :=
  Tendsto diagramA (𝓝[>] 0) (𝓝 (exchangeA β δ)) ∧
    Tendsto diagramB (𝓝[>] 0) (𝓝 (exchangeB δ))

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

theorem exchange_sum :
    Tendsto (fun e => diagramA e+diagramB e) (𝓝[>] 0) (𝓝 (6-8*zetaSum 3)) := by
  have u := maximal_limit both_limits.1 both_limits.2
  rw [sub_self,mul_zero,add_zero] at u
  exact u

/-- Eliminate δ using the two measured coefficients. The regulator
formula involves only the particle graph rules. -/
def extracted (e : ℝ) := (6-(diagramA e+diagramB e))/2

def beta := limUnder (𝓝[>] 0) extracted

theorem extracted_limit : Tendsto extracted (𝓝[>] 0) (𝓝 (4*zetaSum 3)) := by
  convert! (exchange_sum.const_sub 6).div_const 2 using 2
  ring

theorem beta_eq : beta = 4*zetaSum 3 := extracted_limit.limUnder_eq

theorem determined (β : ℝ) : (∃ δ, Fits β δ) ↔ β = beta := by
  simp [fits_iff,beta_eq]

end
end Theory.PlaneWave.Diagram
