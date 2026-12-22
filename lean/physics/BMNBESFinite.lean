import math.BMNBESFinite
import physics.BMNBESEndpoint

/-!
# A real solution in the physical interval for every finite length and coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (freq freq_ge freq_pos)

variable {J n : ℕ} {g x : ℝ}

theorem residual_cont (J n : ℕ) (hg : 0 ≤ g) :
    ContinuousOn (residual J n g) (Icc 0 (π/2)) := by
  intro x hx
  have w : ContinuousAt (freq J g) x := by unfold freq Bethe.band Bethe.waveNumber; fun_prop
  have t : ContinuousAt (fun y => response (coupling J g) y (freq J g y)) x :=
    response_limit tendsto_const_nhds tendsto_id w (freq_ge J hg x) (sinc_pos hx).ne'
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).sub
    ((continuousAt_id.mul (w.sub continuousAt_const)).mul t)

theorem finite_solution (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) :
    ∃ x, Solution J n g x := by
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (by positivity : 0 ≤ π/2) (residual_cont J n hg)
    (show (0:ℝ) ∈ Icc _ _ from ⟨(low J hn g).le,(high h g).le⟩)
  exact ⟨x,(solution_iff hn h g x).mpr ⟨hx,e⟩⟩

end
end Theory.PlaneWave.BES
