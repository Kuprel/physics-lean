import math.BMNFourLimit
import math.BMNBESDual

/-!
# A single positive mode fixes the four-loop dressing coefficient
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Filter Topology
variable {J n : ℕ} {β δ : ℝ} {f x : ℝ → ℝ}

def dressingValue := 4*BES.zetaSum 3

theorem discrepancy (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J)
    (hf : Path (Level J β δ) J n f)
    (s : ∀ᶠ g in 𝓝[>] 0, BES.Solution J n g (x g)) :
    Tendsto (fun g => (f g-(Bethe.energy J g (x g)-2))/g^4) (𝓝[>] 0)
      (𝓝 ((dressingValue-β)*factor J*penalty J n)) := by
  have a := (particle_shift hJ hn h hf).sub (BES.fourth hn h s)
  rw [show -β*factor J*penalty J n - BES.fourthShift J n =
    (dressingValue-β)*factor J*penalty J n by rw [dressingValue,BES.fourthShift]; ring] at a
  apply a.congr
  intro g
  ring

theorem match_iff (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J)
    (hf : Path (Level J β δ) J n f)
    (s : ∀ᶠ g in 𝓝[>] 0, BES.Solution J n g (x g)) :
    Tendsto (fun g => (f g-(Bethe.energy J g (x g)-2))/g^4) (𝓝[>] 0) (𝓝 0) ↔
      β = dressingValue := by
  have a := discrepancy hJ hn h hf s
  constructor
  · intro b
    have u := tendsto_nhds_unique a b
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_right
      (penalty_pos hn h).ne')).resolve_right (factor_pos (by omega)).ne')).symm
  rintro rfl
  simpa using a

def Passes (J n : ℕ) (β δ : ℝ) :=
  ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, Level J β δ g (f g)) ∧
    Tendsto (fun g => (f g-(BES.level J n g-2))/g^4) (𝓝[>] 0) (𝓝 0)

/-- Even choosing the particle level afresh at each coupling cannot
remove the mismatch when the coefficient is wrong. -/
theorem passes_iff (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J) (β δ : ℝ) :
    Passes J n β δ ↔ β = dressingValue := by
  have s : ∀ᶠ g in 𝓝[>] (0:ℝ), BES.Solution J n g (BES.root J n g) := by
    filter_upwards [self_mem_nhdsWithin] with g hg
    exact BES.root_solves hn h (show 0 < g from hg).le
  constructor
  · rintro ⟨f,l,m⟩
    have u : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have v := ((u.pow 3).mul m).add (BES.level_cubic hn h).1.1
    rw [mul_zero,zero_add] at v
    have a : Path (Level J β δ) J n f := by
      refine ⟨l,v.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with g hg
      change 0 < g at hg
      field_simp
      ring
    exact (match_iff hJ hn h a s).mp m
  intro e
  obtain ⟨f,l,m⟩ := (branches hJ β δ).realize ⟨n,by omega⟩
  have a : Path (Level J β δ) J n f := ⟨l,m.1.1⟩
  exact ⟨f,l,(match_iff hJ hn h a s).mpr e⟩

theorem two_limits (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J) {g : ℝ} (hg : 0 < g) :
    (∀ δ, Passes J n (4*BES.zetaSum 3) δ) ∧
    Sphere.Response g n (-2*(g*(n:ℝ)^2)) ∧
    Tendsto (fun K : ℕ => K*(BES.level K n g-bulkEnergy g n)) atTop (𝓝 (-2*(g*(n:ℝ)^2))) :=
  ⟨fun δ => (passes_iff hJ hn h _ δ).mpr rfl,BES.string_test hg hn⟩

end
end Theory.PlaneWave.FourLoop
