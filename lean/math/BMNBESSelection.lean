import math.BMNBESFinite
import math.BMNBESDouble
import math.BMNBetheSlope

/-!
# Selecting the least positive root and verifying both complex scattering equations
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (freq freq_pos energy Quantized)
open Complex (I)

variable {J n : ℕ} {g x : ℝ}

theorem least_solution (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) :
    ∃ x, Solution J n g x ∧ ∀ y, Solution J n g y → x ≤ y := by
  let s := Icc 0 (π/2) ∩ residual J n g ⁻¹' {0}
  have a : IsClosed s := (residual_cont J n hg).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton
  have c : IsCompact s := isCompact_Icc.of_isClosed_subset a inter_subset_left
  have u : s.Nonempty := by
    obtain ⟨x,hx⟩ := finite_solution hn h hg
    exact ⟨x,(solution_iff hn h g x).mp hx⟩
  obtain ⟨x,hx,m⟩ := c.exists_isMinOn u continuousOn_id
  exact ⟨x,(solution_iff hn h g x).mpr hx,fun y hy => m ((solution_iff hn h g y).mp hy)⟩

open Classical in
/-- Choose the first root. No uniqueness assumption enters this definition. -/
def root (J n : ℕ) (g : ℝ) :=
  if a : ∃ x, Solution J n g x ∧ ∀ y, Solution J n g y → x ≤ y then a.choose else 0

def level (J n : ℕ) (g : ℝ) := energy J g (root J n g)

theorem root_solves (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) : Solution J n g (root J n g) := by
  have a := least_solution hn h hg
  rw [root,dif_pos a]
  exact a.choose_spec.1

theorem root_le (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g)
    (hx : x ∈ Icc 0 (π/2)) (hi : 0 ≤ residual J n g x) : root J n g ≤ x := by
  have c := (residual_cont J n hg).mono (Icc_subset_Icc_right hx.2)
  obtain ⟨y,hy,z⟩ := intermediate_value_Icc hx.1 c
    (show (0:ℝ) ∈ Icc _ _ from ⟨(low J hn g).le,hi⟩)
  have a := least_solution hn h hg
  rw [root,dif_pos a]
  exact (a.choose_spec.2 y ((solution_iff hn h g y).mpr
    ⟨⟨hy.1,hy.2.trans hx.2⟩,z⟩)).trans hy.2

theorem Solution.scattering (s : Solution J n g x) (hJ : 0 < J) (hg : 0 < g) :
    let h := coupling J g
    let w := freq J g x
    let F := phase h x w
    HasSum (terms h x (-x) w) ↑F ∧ HasSum (terms h (-x) x w) (-↑F) ∧
    Quantized J x w F ∧ Quantized J (-x) w (-F) ∧
    (energy J g x:ℂ) = 2 + 2*h*I*(charge h x w 1 + charge h (-x) w 1) := by
  have a := coupling_pos hJ hg
  have b := freq_pos J hg.le x
  have u : x ∈ Ioo 0 (π/2) := ⟨s.pos,s.small⟩
  have p : sin x ≠ 0 := (Bethe.positive_sin u).ne'
  have c := charge_sum a p b (dispersion J hg.le x)
  have q : Quantized J x (freq J g x) (phase (coupling J g) x (freq J g x)) := by
    rw [Bethe.quantized_iff p (cos_pos_of_mem_Ioo (Bethe.in_strip u)) b]
    refine ⟨n,?_⟩
    have v := s.zero
    rw [residual_eq J n hg.le u,phaseSize,Bethe.alpha] at v
    rw [Int.cast_natCast]
    linear_combination v
  refine ⟨c.1,c.2,q,q.neg,?_⟩
  rw [energy,Complex.ofReal_mul,Complex.ofReal_ofNat]
  exact charge_energy a p _

end
end Theory.PlaneWave.BES
