import math.LocalSpin
import math.ParticleExchange
import math.HiggsTerms

/-!
# Spin selection in a leading interaction

A full turn on each ordinary external particle is compared with its
local field's spacelike exchange test. Tensor components may carry any
additional pairs of spinor indices. A nonzero invariant multilinear
vertex then has an even number of negative exchange signs. In the
dimension-four truncation this leaves a single fermion pair, with at
most one derivative or scalar. Hypercharge selects the possible
left-right terms for one doublet.
-/
namespace Theory.VertexRules
open AllParticles ParticleExchange SpinParticle Wigner Finset SpectralBoost
noncomputable section

def Field (l : Label) (ε : ℝ) :=
  ordinary l ∧ ∃ (k : ℕ) (S T : Spectrum (index l + 2*k)) (x : ℝ),
    0 < x ∧ (ε = 1 ∨ ε = -1) ∧ (S.μ ≠ 0 ∨ T.μ ≠ 0) ∧ LocalSpin.LocalAt S T ε x

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (U : ∀ i, SharpMass.Action (H i)) (hu : ∀ i, SharpMass.Eligible (U i))
    (ε : ι → ℝ) (hf : ∀ i l, Represents (U i) l → Field l (ε i))
    (V : MultilinearMap (RingHom.id ℂ) H ℂ)
    (hv : ∃ w, V w ≠ 0)
    (sym : ∀ w, V (fun i => U i fullTurn (w i)) = V w)

def fermions (ε : ι → ℝ) := (univ.filter fun i => ε i = -1).card

open HiggsTerms Charges AnomalyTraces

def scalarCharge : Option Scalar → ℝ
  | none => 0
  | some H => charge H

end
end Theory.VertexRules
