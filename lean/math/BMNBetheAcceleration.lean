import math.BMNBetheForce
import math.BMNBetheSpectra

/-!
# The second momentum correction from the finite scattering equation
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def acceleration (J n : ℕ) (d : ℝ) :=
  (secondCoeff J n / 2 * -mix (angle J n) +
    firstCoeff J n / 2 * (-displacement J n * mixSlope (angle J n) +
      firstCoeff J n / 2 * mix (angle J n) * (cos (angle J n)^2 - d))) / (J+1)

variable {J n : ℕ} {d : ℝ}

def branchRoot (J n : ℕ) (d g : ℝ) := root J n g d
def onShell (J n : ℕ) (d g : ℝ) := freq J g (branchRoot J n d g)

theorem root_first (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    First (branchRoot J n d) (angle J n) (displacement J n) := by
  obtain ⟨x,k,hx⟩ := weak_solutions d hn h
  have t : First x (angle J n) (displacement J n) := ⟨hx,weak_rate hn h k hx⟩
  refine t.congr ?_
  filter_upwards [self_mem_nhdsWithin,k] with g hg u
  exact u.eq_root hn h (show 0 < g from hg).le hd

theorem shell_ratio (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    First (fun g => (onShell J n d g-1)/g) (firstCoeff J n/2) (secondCoeff J n/2) := by
  refine ((First.of_expansion (level_weak hn h hd)).div_const 2).congr
    (Eventually.of_forall ?_)
  intro g
  dsimp only [onShell,branchRoot,level,energy]
  ring

theorem shell_first (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    First (onShell J n d) 1 (firstCoeff J n/2) := by
  have t := (shell_ratio hn h hd).from_quotient
  exact ⟨by simpa using t.value.add_const 1,(shell_ratio hn h hd).value⟩

theorem second_root (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    First (fun g => (branchRoot J n d g-angle J n)/g)
      (displacement J n) (acceleration J n d) := by
  have hs : sinc (angle J n) ≠ 0 := by
    rw [sinc_of_ne_zero (angle_pos J hn).ne']
    exact div_ne_zero (positive_sin ⟨angle_pos J hn,angle_lt h⟩).ne' (angle_pos J hn).ne'
  have k := force_variation d (root_first hn h hd) (shell_first hn h hd) hs
  have t := ((shell_ratio hn h hd).mul k).div_const ((J:ℝ)+1)
  rw [show (firstCoeff J n/2 * -mix (angle J n))/((J:ℝ)+1) =
    displacement J n by rw [displacement,mix]; field_simp] at t
  apply t.congr
  filter_upwards [self_mem_nhdsWithin] with g hg
  have gp : 0 < g := hg
  have s := root_solves hn h gp.le hd
  have p := s.factored gp.le
  rw [← nodes J n] at p
  simp only [force,onShell,branchRoot]
  field_simp
  linear_combination -p

end
end Theory.PlaneWave.Bethe
