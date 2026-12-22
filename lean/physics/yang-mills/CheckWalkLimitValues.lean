import CheckWalkLimit
import CheckBandsValues
import CheckCutoffValues

/-!
# A restriction on bare adjoint transport of the energy signal

Even a fixed polynomial amplification of a bounded color source
cannot carry the observed correlation at fixed separation. This
addresses powers of covariant averaging, without identifying
them with the physical transfer operator.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonWalk YM.Lattice YM.Wilson
open YangMills Wilson Wilson.ObservablePhases Reflected
open Blocking
open scoped Classical

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

/-- Any bound on an energy reading by a polynomially amplified
single color transport plus an error needs the error to carry an
arbitrarily large fraction of the reading in the ordered limit. -/
theorem energy_vs_walk (i k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ (f : M.ColorField b), M.SliceSource f →
      ∀ n x, M.meshCount b ≤ height x →
        (M.meshCount b : ℝ)^k * M.transportedNorm b f n x < ε * M.reading b i := by
  have s := M.level_pos i
  have r : Tendsto (fun b => M.reading b i) latticeLimit (𝓝 (M.level i)) := M.reading_limit i
  filter_upwards [r.eventually (lt_mem_nhds (half_lt_self s)),
    M.walk_small k (mul_pos p (half_pos s))] with b t w
  exact fun f e n x j => (w f e n x j).trans (mul_lt_mul_of_pos_left t p)

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.energy_vs_walk
