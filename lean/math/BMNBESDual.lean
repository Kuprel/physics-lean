import math.BMNBESFourth
import math.BMNBESStringTest
import math.BMNThreeExample

/-!
# One dynamical phase passes the weak particle and strong string tests
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Filter Topology Set
open ThreeLoop (Branches Path FromDiagrams)

variable {J n : ℕ} {g : ℝ} {x f : ℝ → ℝ} {E : ℝ → ℝ → Prop}

theorem cubic_branch (hn : 0 < n) (h : 2*n ≤ J) (s : ∀ᶠ g in 𝓝[>] 0, Solution J n g (x g)) :
    Bethe.Cubic J n (fun g => Bethe.energy J g (x g)-2) (Bethe.thirdCoeff J n 0) := by
  have t : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have q := (t.mul (fourth hn h s)).add (Bethe.level_cubic hn h (left_mem_Icc.mpr zero_le_one)).2
  rw [zero_mul,zero_add] at q
  apply ThreeLoop.cubic_of_rate
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  field_simp
  ring

theorem level_cubic (hn : 0 < n) (h : 2*n ≤ J) :
    Bethe.Cubic J n (fun g => level J n g-2) (Bethe.thirdCoeff J n 0) := by
  apply cubic_branch (x := root J n) hn h
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact root_solves hn h (show 0 < g from hg).le

theorem any_particle (s : Branches E J) (hn : 0 < n) (h : 2*n ≤ J)
    (hf : Path E J n f) (t : ∀ᶠ g in 𝓝[>] 0, Solution J n g (x g)) :
    Tendsto (fun g => (f g - (Bethe.energy J g (x g)-2))/g^3) (𝓝[>] 0) (𝓝 0) := by
  have q := (s.any (by omega) h hf).2.sub (cubic_branch hn h t).2
  rw [sub_self] at q
  apply q.congr
  intro g
  rw [← sub_div,sub_sub_sub_cancel_right]

def ParticleTest (E : ℝ → ℝ → Prop) (J n : ℕ) :=
  ∃ f : ℝ → ℝ, Path E J n f ∧
    Tendsto (fun g => (f g - (level J n g-2))/g^3) (𝓝[>] 0) (𝓝 0)

theorem particle_test (s : Branches E J) (hn : 0 < n) (h : 2*n ≤ J) :
    ParticleTest E J n := by
  obtain ⟨f,a,b⟩ := s.realize ⟨n,by omega⟩
  have t : Path E J n f := ⟨a,b.1.1⟩
  refine ⟨f,t,any_particle (x := root J n) s hn h t ?_⟩
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact root_solves hn h (show 0 < g from hg).le

theorem two_limits (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 < g) :
    ParticleTest (ThreeLoop.Actual J) J n ∧
    (∀ r, ParticleTest (fun z => FromDiagrams J r (factor J*z)) J n) ∧
    Sphere.Response g n (-2*(g*(n:ℝ)^2)) ∧
    Tendsto (fun K : ℕ => K*(level K n g-bulkEnergy g n)) atTop (𝓝 (-2*(g*(n:ℝ)^2))) :=
  ⟨particle_test (ThreeLoop.finite_branches (by omega)) hn h,
    fun r => particle_test (ThreeLoop.schemes (by omega) r) hn h,string_test hg hn⟩

/-- An asymptotic scattering prediction. A length-four finite-size term can
also contribute at this order. -/
theorem shortest_shift :
    Tendsto (fun g => (level 2 1 g - Bethe.level 2 1 g 0)/(factor 2*g)^4)
      (𝓝[>] 0) (𝓝 (-288*zetaSum 3)) := by
  have h := (level_fourth (n := 1) (J := 2) (by decide) (by decide)).div_const (factor 2^4)
  have p := factor_pos (show 0 < 2 by decide)
  rw [fourthShift,ThreeLoop.four_gap,show -4*zetaSum 3*factor 2*(72*factor 2^3)/factor 2^4 =
    -288*zetaSum 3 by field_simp; ring] at h
  apply h.congr
  intro g
  rw [mul_pow,mul_comm (factor 2^4),div_mul_eq_div_div]

end
end Theory.PlaneWave.BES
