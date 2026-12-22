import math.BMNBESWeakRoots
import physics.BMNBESFinite

/-!
# Every branch at fixed length approaches the same free mode
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (freq band waveNumber)

variable {J n : ℕ} {x : ℝ → ℝ}

theorem weak_residual (J n : ℕ) {α : Type*} {l : Filter α} {g y : α → ℝ} {a : ℝ}
    (t : Tendsto g l (𝓝 0)) (u : Tendsto y l (𝓝 a)) (ha : a ∈ Icc 0 (π/2)) :
    Tendsto (fun i => residual J n (g i) (y i)) l (𝓝 (((J:ℝ)+1)*a-phaseSize n)) := by
  have w := weak_freq J t u
  have v := response_limit (weak_h J t) u w le_rfl (sinc_pos ha).ne'
  simpa only [residual,sub_self,mul_zero,zero_mul,sub_zero] using
    ((u.const_mul ((J:ℝ)+1)).sub_const (phaseSize n)).sub ((u.mul (w.sub_const 1)).mul v)

theorem weak_roots (s : ∀ᶠ g in 𝓝[>] 0, Solution J n g (x g)) :
    Tendsto x (𝓝[>] 0) (𝓝 (angle J n)) := by
  apply (isCompact_Icc (a := (0:ℝ)) (b := π/2)).tendsto_nhds_of_unique_mapClusterPt
    (s.mono fun _ a => ⟨a.pos.le,a.small.le⟩)
  intro a ha h
  obtain ⟨f,hx,hf⟩ := h.exists_seq_tendsto
  have t := weak_residual J n (hf.mono_right nhdsWithin_le_nhds) hx ha
  have r : Tendsto (fun k => residual J n (f k) ((x ∘ f) k)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hf.eventually s] with k u
    exact u.zero.symm
  have e := sub_eq_zero.mp (tendsto_nhds_unique t r)
  rw [angle,eq_div_iff (by positivity),mul_comm]
  exact e

end
end Theory.PlaneWave.BES
