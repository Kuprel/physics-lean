import math.QuantumIsolation
import math.QuantumCenter

/-!
# Interior correlations near the singular boundary

The systems can grow arbitrarily fast as the spheres shrink.
-/
namespace Theory.QuantumIsolation
noncomputable section
open Matrix Composite Shannon ConditionalInformation Real TraceDistance
  Filter Topology KruskalRadius QuantumCenter
open scoped ComplexOrder

theorem shrinking {ι : Type*} {l : Filter ι} {z : ι → Plane} (G ℏ R : ℝ)
    (hd : ∀ᶠ i in l, z i ∈ region) (ht : Tendsto (fun i => (z i).1 * (z i).2) l (𝓝 1))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      {ρ : Matrix (A × B) (A × B) ℂ} (hp : ρ.PosSemidef), ρ.trace = 1 →
      vonNeumann 1 (ptraceB ρ) ≤ budget G ℏ (radius R (z i)) →
      mutualInformation 1 ρ < ε ∧ distance hp (separate_pos hp) < ε := by
  have h := vanishing G ℏ R hd ht
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)),
    h.eventually (gt_mem_nhds (by positivity : 0 < ε^2))] with i h1 h2
  intro A B _ _ _ _ ρ hp tr fit
  refine ⟨?_,lt_of_pow_lt_pow_left₀ 2 he.le (((decoupling hp tr).trans fit).trans_lt h2)⟩
  linarith only [information hp tr,fit,h1]

end
end Theory.QuantumIsolation
