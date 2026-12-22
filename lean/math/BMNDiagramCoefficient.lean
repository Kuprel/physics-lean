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

theorem exchange_sum :
    Tendsto (fun e => diagramA e+diagramB e) (𝓝[>] 0) (𝓝 (6-8*zetaSum 3)) := by
  have u := maximal_limit both_limits.1 both_limits.2
  rw [sub_self,mul_zero,add_zero] at u
  exact u

/-- Eliminate δ using the two measured coefficients. The regulator
formula involves only the particle graph rules. -/
def extracted (e : ℝ) := (6-(diagramA e+diagramB e))/2

theorem extracted_limit : Tendsto extracted (𝓝[>] 0) (𝓝 (4*zetaSum 3)) := by
  convert! (exchange_sum.const_sub 6).div_const 2 using 2
  ring

end
end Theory.PlaneWave.Diagram
