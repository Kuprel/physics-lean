import physics.BMNBESRate
import math.BMNBetheMatch

/-!
# Agreement with the curvature calculation and the sharp projected string cutoff
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Filter Topology

variable {g : ℝ} {n : ℕ}

theorem string_test (hg : 0 < g) (hn : 0 < n) :
    Sphere.Response g n (-2*(g*(n:ℝ)^2)) ∧
    Tendsto (fun J : ℕ => J*(level J n g-bulkEnergy g n)) atTop (𝓝 (-2*(g*(n:ℝ)^2))) :=
  ⟨(Sphere.response_iff hg.le hn _).mpr rfl,level_rate hg hn⟩

theorem afs_limit (hg : 0 < g) (hn : 0 < n) :
    Tendsto (fun J : ℕ => J*(level J n g-Bethe.level J n g 1)) atTop (𝓝 0) := by
  have t := (level_rate hg hn).sub
    (Bethe.level_rate hg.le (Set.right_mem_Icc.mpr zero_le_one) hn)
  rw [(Bethe.matches_iff hg hn 1).mpr rfl,sub_self] at t
  apply t.congr
  intro J
  ring

/-- A comparison with an actual level of the projected string Hamiltonian. -/
theorem match_iff {ι : Type*} {F : Filter ι} [F.NeBot] {M J : ι → ℕ}
    (hg : 0 < g) (hn : 0 < n) (hM : Tendsto M F atTop) (hJ : Tendsto J F atTop) :
    (∃ e : ι → ℝ, (∀ᶠ i in F, Modes.Level (M i) g (1/(J i:ℝ)) (e i)) ∧
      Tendsto (fun i => J i*(level (J i) n g - e i)) F (𝓝 0)) ↔
      Tendsto (fun i => ((M i:ℝ)+1)^2/(J i:ℝ)) F (𝓝 0) := by
  rw [← Cutoff.charge_threshold hg hM hJ n]
  have u := (level_rate hg hn).comp hJ
  constructor
  · rintro ⟨e,k,t⟩
    refine ⟨e,k,?_⟩
    have a := u.sub t
    rw [sub_zero] at a
    apply a.congr
    intro i
    rw [Function.comp_apply]
    ring
  rintro ⟨e,k,t⟩
  refine ⟨e,k,?_⟩
  have a := u.sub t
  rw [sub_self] at a
  apply a.congr
  intro i
  rw [Function.comp_apply]
  ring

end
end Theory.PlaneWave.BES
