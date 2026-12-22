import math.WernerProjectors
import physics.WernerLocality

/-!
# Complete projective measurements of a qubit

Every such measurement, including one with zero projections, is a
deterministic relabelling of a spin measurement. Both signs may receive
the same label. All outcomes and trials are retained.
-/
namespace Theory.WernerLocality
noncomputable section
open Matrix NoisyBell Qubit GrothendieckThree Measurement
open scoped Kronecker
variable {m n : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem projective_threshold {v : ℝ} (hv : 0 ≤ v) :
    ProjectorLocal (state v) ↔ v ≤ 1 / K :=
  (reduce_projectors _).trans (spin_threshold hv)

theorem visibility :
    sSup {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ ProjectorLocal (state v)} = 1 / K := by
  have hk := K_bounds.1
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hr : 0 ≤ 1 / K := by positivity
  have hm : 1 / K ∈ {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ ProjectorLocal (state v)} :=
    ⟨⟨hr, (div_le_iff₀ hk').mpr (by simpa using hk)⟩,(projective_threshold hr).mpr le_rfl⟩
  have hb : ∀ v ∈ {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ ProjectorLocal (state v)}, v ≤ 1 / K :=
    fun _ hv => (projective_threshold hv.1.1).mp hv.2
  exact le_antisymm (csSup_le ⟨_,hm⟩ hb) (le_csSup ⟨_,fun _ hy => hb _ hy⟩ hm)

end
end Theory.WernerLocality
