import math.BMNBESEndpoint
import math.BMNBetheFinite

/-!
# A real solution in the physical interval for every finite length and coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (freq freq_ge freq_pos)

/-- g = λ/J² and coupling J g = √λ/(4π). -/
def coupling (J : ℕ) (g : ℝ) := (J:ℝ)*(√g/(4*π))

def residual (J n : ℕ) (g x : ℝ) :=
  ((J:ℝ)+1)*x - phaseSize n - x*(freq J g x-1)*response (coupling J g) x (freq J g x)

structure Solution (J n : ℕ) (g x : ℝ) : Prop where
  pos : 0 < x
  small : x < π/2
  zero : residual J n g x = 0

variable {J n : ℕ} {g x : ℝ}

theorem coupling_sq (J : ℕ) (hg : 0 ≤ g) : coupling J g^2 = factor J * g := by
  rw [coupling,mul_pow,div_pow,sq_sqrt hg,factor]
  ring

theorem coupling_pos (hJ : 0 < J) (hg : 0 < g) : 0 < coupling J g := by
  unfold coupling
  positivity

theorem dispersion (J : ℕ) (hg : 0 ≤ g) (x : ℝ) :
    freq J g x^2 = 1+16*coupling J g^2*sin x^2 := by
  rw [Bethe.freq_sq J hg,Bethe.band,Bethe.waveNumber,coupling_sq J hg,factor]
  ring

theorem residual_split (J n : ℕ) (g x : ℝ) :
    residual J n g x = Bethe.residual J n g 0 x - phase (coupling J g) x (freq J g x) := by
  rw [residual,Bethe.residual,phase,response]
  ring

theorem residual_eq (J n : ℕ) (hg : 0 ≤ g) (hx : x ∈ Ioo 0 (π/2)) :
    residual J n g x = ((J:ℝ)+2)*x - phaseSize n -
      Bethe.alpha x (freq J g x) - phase (coupling J g) x (freq J g x) := by
  rw [residual_split,Bethe.residual_eq J n 0 hg hx,zero_mul,sub_zero]

theorem residual_cont (J n : ℕ) (hg : 0 ≤ g) :
    ContinuousOn (residual J n g) (Icc 0 (π/2)) := by
  intro x hx
  have w : ContinuousAt (freq J g) x := by unfold freq Bethe.band Bethe.waveNumber; fun_prop
  have t : ContinuousAt (fun y => response (coupling J g) y (freq J g y)) x :=
    response_limit tendsto_const_nhds tendsto_id w (freq_ge J hg x) (sinc_pos hx).ne'
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).sub
    ((continuousAt_id.mul (w.sub continuousAt_const)).mul t)

theorem low (J : ℕ) (hn : 0 < n) (g : ℝ) : residual J n g 0 < 0 := by
  simpa [residual] using (show 0 < phaseSize n by unfold phaseSize; positivity)

theorem high (h : 2*n ≤ J) (g : ℝ) : 0 < residual J n g (π/2) := by
  have v : 2*(n:ℝ) ≤ J := by exact_mod_cast h
  rw [residual,response_edge,mul_zero,sub_zero,phaseSize]
  nlinarith [mul_le_mul_of_nonneg_right v pi_pos.le, pi_pos]

theorem solution_iff (hn : 0 < n) (h : 2*n ≤ J) (g x : ℝ) :
    Solution J n g x ↔ x ∈ Icc 0 (π/2) ∧ residual J n g x = 0 := by
  refine ⟨fun q => ⟨⟨q.pos.le,q.small.le⟩,q.zero⟩,?_⟩
  rintro ⟨⟨a,b⟩,z⟩
  exact ⟨a.lt_of_ne (by rintro rfl; exact (low J hn g).ne z),
    b.lt_of_ne (by rintro rfl; exact (high h g).ne' z),z⟩

theorem finite_solution (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) :
    ∃ x, Solution J n g x := by
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (by positivity : 0 ≤ π/2) (residual_cont J n hg)
    (show (0:ℝ) ∈ Icc _ _ from ⟨(low J hn g).le,(high h g).le⟩)
  exact ⟨x,(solution_iff hn h g x).mpr ⟨hx,e⟩⟩

end
end Theory.PlaneWave.BES
