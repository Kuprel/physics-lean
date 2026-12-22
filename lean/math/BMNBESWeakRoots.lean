import math.BMNBESFinite

/-!
# Every branch at fixed length approaches the same free mode
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (freq band waveNumber)

variable {J n : ℕ} {x : ℝ → ℝ}

theorem weak_h (J : ℕ) {α : Type*} {l : Filter α} {g : α → ℝ}
    (t : Tendsto g l (𝓝 0)) : Tendsto (fun i => coupling J (g i)) l (𝓝 0) := by
  simpa [coupling] using (t.sqrt.div_const (4*π)).const_mul (J:ℝ)

theorem weak_freq (J : ℕ) {α : Type*} {l : Filter α} {g y : α → ℝ} {a : ℝ}
    (t : Tendsto g l (𝓝 0)) (u : Tendsto y l (𝓝 a)) :
    Tendsto (fun i => freq J (g i) (y i)) l (𝓝 1) := by
  have b : Continuous (band J) := by unfold band waveNumber; fun_prop
  simpa [freq,Function.comp_def] using ((t.mul ((b.tendsto _).comp u)).const_add 1).sqrt

theorem weak_h_pos (hJ : 0 < J) : Tendsto (coupling J) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨weak_h J nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact coupling_pos hJ hg

end
end Theory.PlaneWave.BES
