import math.BMNThreeBranches
import math.BMNBetheOrders
import math.BMNBetheMatch

/-!
# The local swaps and the string response select different constant phases
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set
variable {J n : ℕ} {g d : ℝ} {f : ℝ → ℝ}

def penalty (J n : ℕ) := firstCoeff J n^3*cos (angle J n)^2/(2*((J:ℝ)+1))

theorem penalty_pos (hn : 0 < n) (h : 2*n ≤ J) : 0 < penalty J n := by
  have a := factor_pos (show 0 < J by omega)
  have b := eigen_pos hn h
  have c : 0 < cos (angle J n) := cos_pos_of_mem_Ioo (Bethe.in_strip
    ⟨by unfold angle; positivity,angle_lt h⟩)
  rw [penalty,← Comparison.factor_eigen]
  positivity

variable {E : ℝ → ℝ → Prop}

theorem Branches.gap (s : Branches E J) (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1)
    (hf : Path E J n f) :
    Tendsto (fun g => (f g-(Bethe.level J n g d-2))/g^3) (𝓝[>] 0) (𝓝 (d*penalty J n)) := by
  have t := (s.any (by omega) h hf).2.sub (Bethe.level_cubic hn h hd).2
  rw [show Bethe.thirdCoeff J n 0 - Bethe.thirdCoeff J n d = d*penalty J n by
    rw [Bethe.third_diff,penalty]; ring] at t
  apply t.congr
  intro g
  rw [← sub_div,sub_sub_sub_cancel_right]

def Fits (E : ℝ → ℝ → Prop) (J n : ℕ) (d : ℝ) :=
  ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, E g (f g)) ∧
    Tendsto (fun g => (f g-(Bethe.level J n g d-2))/g^3) (𝓝[>] 0) (𝓝 0)

/-- There is no regularity or branch-selection condition on the particle levels. -/
theorem Branches.fits_iff (s : Branches E J) (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    Fits E J n d ↔ d = 0 := by
  constructor
  · rintro ⟨f,a,b⟩
    have c := b.add (Bethe.level_cubic hn h hd).2
    rw [zero_add] at c
    have l : Bethe.Cubic J n f (Bethe.thirdCoeff J n d) := by
      apply cubic_of_rate
      apply c.congr
      intro g
      rw [← add_div,sub_add_sub_cancel]
    have t := s.gap hn h hd (f := f) ⟨a,l.1.1⟩
    exact (mul_eq_zero.mp (tendsto_nhds_unique t b)).resolve_right (penalty_pos hn h).ne'
  rintro rfl
  obtain ⟨f,a,b⟩ := s.realize ⟨n,by omega⟩
  exact ⟨f,a,by simpa using s.gap hn h hd (f := f) ⟨a,b.1.1⟩⟩

abbrev Tracks (J n : ℕ) (d : ℝ) := Fits (Actual J) J n d

theorem particle_iff (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    Tracks J n d ↔ d = 0 :=
  (finite_branches (by omega : 2 ≤ J)).fits_iff hn h hd

theorem no_constant (hg : 0 < g) (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    ¬ (Tracks J n d ∧ ∃ b, Sphere.Response g n b ∧
      Tendsto (fun K : ℕ => K*(Bethe.level K n g d-bulkEnergy g n)) atTop (𝓝 b)) := by
  rw [particle_iff hn h hd,Bethe.string_iff hg hd hn]
  rintro ⟨rfl,e⟩
  exact zero_ne_one e

theorem no_cutoff {ι : Type*} {F : Filter ι} [F.NeBot] {M K : ι → ℕ}
    (hg : 0 < g) (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1)
    (hM : Tendsto M F atTop) (hK : Tendsto K F atTop) :
    ¬ (Tracks J n d ∧ Bethe.Agreement F M K g d n) := by
  rw [particle_iff hn h hd,Bethe.match_iff hg hn hd hM hK]
  rintro ⟨rfl,e,_⟩
  exact zero_ne_one e

end
end Theory.PlaneWave.ThreeLoop
