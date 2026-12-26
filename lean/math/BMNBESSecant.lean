import math.BMNBESSelection
import math.BMNBetheDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A comparison with the undressed equation without dividing by a root separation
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set
open Bethe (aspect speed freq)

def aspectRate (J : ℕ) (g z : ℝ) := speed z (freq J g z)

def Intermediate (J : ℕ) (g x y z : ℝ) :=
  z ∈ uIcc x y ∧ aspect J g x - aspect J g y = (x-y)*aspectRate J g z

open Classical in
def middle (J : ℕ) (g x y : ℝ) :=
  if h : ∃ z, Intermediate J g x y z then h.choose else x

def slopeFactor (J : ℕ) (g x y : ℝ) :=
  (J:ℝ)+2 - aspectRate J g (middle J g x y)

variable {J n : ℕ} {g x y : ℝ}

theorem increasing_mean (J : ℕ) (hg : 0 ≤ g) (a : 0 < x) (b : y < π/2) (c : x < y) :
    ∃ z, Intermediate J g x y z := by
  have d (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt (aspect J g) (aspectRate J g z) z :=
    Bethe.aspect_deriv J hg (Icc_subset_Ioo a b hz)
  obtain ⟨z,hz,k⟩ := exists_hasDerivAt_eq_slope (aspect J g) (aspectRate J g) c
    (fun z hz => (d z hz).continuousAt.continuousWithinAt)
    (fun z hz => d z (Ioo_subset_Icc_self hz))
  refine ⟨z,by rw [uIcc_of_le c.le]; exact Ioo_subset_Icc_self hz,?_⟩
  rw [eq_div_iff (sub_pos.mpr c).ne'] at k
  linear_combination k

theorem intermediate (J : ℕ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) (hy : y ∈ Ioo 0 (π/2)) :
    Intermediate J g x y (middle J g x y) := by
  have a : ∃ z, Intermediate J g x y z := by
    rcases lt_trichotomy x y with c|c|c
    · exact increasing_mean J hg hx.1 hy.2 c
    · subst y; exact ⟨x,by simp [Intermediate]⟩
    obtain ⟨z,hz,e⟩ := increasing_mean J hg hy.1 hx.2 c
    exact ⟨z,by rw [uIcc_comm]; exact hz, by linear_combination -e⟩
  rw [middle,dite_eq_left a]
  exact a.choose_spec

theorem middle_mem (J : ℕ) (g x y : ℝ) : middle J g x y ∈ uIcc x y := by
  unfold middle
  split
  · rename_i h; exact h.choose_spec.1
  exact left_mem_uIcc

theorem middle_limit {ι : Type*} {l : Filter ι} {X Y : ι → ℝ} {u : ℝ}
    (K : ι → ℕ) (G : ι → ℝ) (a : Tendsto X l (𝓝 u)) (b : Tendsto Y l (𝓝 u)) :
    Tendsto (fun i => middle (K i) (G i) (X i) (Y i)) l (𝓝 u) := by
  have m := a.min b
  have r := a.max b
  rw [min_self] at m
  rw [max_self] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le m r
    (fun _ => (middle_mem _ _ _ _).1) (fun _ => (middle_mem _ _ _ _).2)

theorem Solution.compare (hx : Solution J n g x) (hy : Bethe.Solution J n g 0 y) (hg : 0 ≤ g) :
    (x-y)*slopeFactor J g x y = phase (coupling J g) x (freq J g x) := by
  have a : x ∈ Ioo 0 (π/2) := ⟨hx.pos,hx.small⟩
  have b : y ∈ Ioo 0 (π/2) := ⟨hy.pos,hy.small⟩
  have h := hx.zero
  rw [residual_eq J n hg a,phaseSize,Bethe.alpha] at h
  have k := hy.branch
  rw [Bethe.Branch,zero_mul,add_zero] at k
  have z := (intermediate J hg a b).2
  rw [aspect,aspect,Bethe.alpha,Bethe.alpha] at z
  rw [slopeFactor]
  linear_combination h - k + z

end
end Theory.PlaneWave.BES
