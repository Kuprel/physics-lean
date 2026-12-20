import math.BMNModesSecond

/-!
# Independence of the energy expansion from eigenvalue selection
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Filter Topology Matrix
variable {M : ℕ} {g : ℝ}

theorem level_index (hg : 0 ≤ g) {z b : ℝ} (h : Level M g z b) :
    ∃ i, (symmetric M hg z).eigenvalues i = b := by
  obtain ⟨v,hv,he⟩ := h
  have a : Module.End.HasEigenvector (toLin' (hamiltonian M g z)) b v :=
    ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩
  have s := (Module.End.hasEigenvalue_of_hasEigenvector a).mem_spectrum
  rwa [spectrum_toLin',(symmetric M hg z).spectrum_real_eq_range_eigenvalues] at s

theorem exhaust (hg : 0 ≤ g) {z : ℝ} {F : Gap M → ℝ}
    (h : ∀ i, Level M g z (F i)) (d : Function.Injective F) {b : ℝ}
    (hb : Level M g z b) : ∃ i, F i = b := by
  choose k hk using fun i => level_index hg (h i)
  have u : Function.Injective k := by
    intro i j e
    apply d
    rw [← hk,← hk,e]
  obtain ⟨l,hl⟩ := level_index hg hb
  obtain ⟨i,rfl⟩ := (Fintype.bijective_iff_injective_and_card k).mpr ⟨u,rfl⟩ |>.2 l
  exact ⟨i,(hk i).symm.trans hl⟩

theorem separated {F : Gap M → ℝ → ℝ} (hg : 0 < g)
    (h : ∀ i, Tendsto (F i) (𝓝 0) (𝓝 (bulkEnergy g i.val))) :
    ∀ᶠ z in 𝓝 (0:ℝ), Function.Injective (fun i => F i z) := by
  simp only [Function.Injective,eventually_all]
  intro i j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ _ => e
  have d : bulkEnergy g i.val - bulkEnergy g j.val ≠ 0 :=
    sub_ne_zero.mpr fun k => e (Fin.ext ((energy_strict hg).injective k))
  exact (((h i).sub (h j)).eventually_ne d).mono fun _ a b => (a (sub_eq_zero.mpr b)).elim

/-- At fixed bandwidth every level tending to the nth free energy has
the same linear and quadratic coefficients, even for a discontinuous
choice of eigenvalue away from zero. -/
theorem any_level (hg : 0 < g) (n : Gap M) {f : ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝[≠] (0:ℝ), Level M g z (f z))
    (t : Tendsto f (𝓝[≠] 0) (𝓝 (bulkEnergy g n.val))) :
    Tendsto (fun z => (f z - forecast g z n.val)/z^2) (𝓝[≠] 0)
      (𝓝 (iteration g n.val M)) := by
  choose F lev zero der rate using fun i : Gap M => branch2 hg i
  have u (i : Gap M) : Tendsto (F i) (𝓝 0) (𝓝 (bulkEnergy g i.val)) := by
    rw [← zero i]
    exact (der i).continuousAt
  have a : ∀ᶠ z in 𝓝[≠] (0:ℝ), ∀ i : Gap M, F i z = f z → i = n := by
    rw [eventually_all]
    intro i
    by_cases e : i = n
    · exact Eventually.of_forall fun _ _ => e
    have d : bulkEnergy g i.val - bulkEnergy g n.val ≠ 0 :=
      sub_ne_zero.mpr fun k => e (Fin.ext ((energy_strict hg).injective k))
    have r := (((u i).mono_left nhdsWithin_le_nhds).sub t).eventually_ne d
    exact r.mono fun _ a b => (a (sub_eq_zero.mpr b)).elim
  apply (rate n).congr'
  filter_upwards [h,a,(separated hg u).filter_mono nhdsWithin_le_nhds] with z hz az sz
  obtain ⟨i,hi⟩ := exhaust hg.le (fun j => lev j z) sz hz
  rw [az i hi] at hi
  simp only [hi]

end
end Theory.PlaneWave.Modes
