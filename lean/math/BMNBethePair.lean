import math.BMNBetheUnit
import math.BMNSinc

/-!
# Solutions on a numbered branch and their complex scattering equations
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology

def strength (J : ℕ) (g : ℝ) := g*(J:ℝ)^2/(8*π^2)
def waveNumber (J : ℕ) (x : ℝ) := (J:ℝ)/π * sin x
def band (J : ℕ) (x : ℝ) := waveNumber J x ^ 2
def freq (J : ℕ) (g x : ℝ) := √(1+g*band J x)
def energy (J : ℕ) (g x : ℝ) := 2*freq J g x
def excess (J : ℕ) (g x : ℝ) := energy J g x-2

structure Solution (J n : ℕ) (g d x : ℝ) : Prop where
  pos : 0 < x
  small : x < π/2
  branch : Branch J n d x (freq J g x)

variable {J n : ℕ} {g d x : ℝ}

theorem band_eq (J n : ℕ) : band J (angle J n) = firstCoeff J n := by
  rw [band,waveNumber,firstCoeff,mul_pow,div_pow]

theorem freq_sq (J : ℕ) (hg : 0 ≤ g) (x : ℝ) :
    freq J g x ^ 2 = 1+g*band J x := by
  rw [freq,sq_sqrt (by unfold band; positivity)]

theorem freq_ge (J : ℕ) (hg : 0 ≤ g) (x : ℝ) : 1 ≤ freq J g x := by
  unfold freq band
  rw [le_sqrt (by norm_num) (by positivity)]
  simpa using mul_nonneg hg (sq_nonneg (waveNumber J x))

theorem freq_pos (J : ℕ) (hg : 0 ≤ g) (x : ℝ) : 0 < freq J g x :=
  zero_lt_one.trans_le (freq_ge J hg x)

theorem freq_shift (J : ℕ) (hg : 0 ≤ g) (x : ℝ) :
    freq J g x-1 = g*band J x / (freq J g x+1) := by
  have hp := freq_pos J hg x
  rw [eq_div_iff (by positivity)]
  linear_combination freq_sq J hg x

theorem Solution.sin_pos (h : Solution J n g d x) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi h.pos (by linarith [h.small,pi_pos])

theorem Solution.in_range (h : Solution J n g d x) : x ∈ Ioo (-(π/2)) (π/2) :=
  ⟨by linarith [h.pos,pi_pos],h.small⟩

theorem Solution.cos_pos (h : Solution J n g d x) : 0 < cos x :=
  cos_pos_of_mem_Ioo h.in_range

theorem Solution.factored (h : Solution J n g d x) (hg : 0 ≤ g) :
    ((J:ℝ)+1)*x - n*π = x*(freq J g x-1)*response d x (freq J g x) :=
  (branch_iff J n d h.in_range (freq_pos J hg x)).mp h.branch

/-- Both complex equations use the sum of the charge products, with the physical
sign for the ordering of the two momenta. The energy is the second charge. -/
theorem Solution.scattering (h : Solution J n g d x) (hJ : 0 < J) (hg : 0 < g) :
    let T := strength J g
    let w := freq J g x
    ∃ F, HasSum (wedge T x (-x) w) F ∧ HasSum (wedge T (-x) x w) (-F) ∧
      Quantized J x w (d*F) ∧ Quantized J (-x) w (d*(-F)) ∧
      energy J g x = 2 + T * (charge T x w 1 + charge T (-x) w 1) := by
  have ht : 0 < strength J g := by unfold strength; positivity
  have hp := freq_pos J hg.le x
  have rel : freq J g x ^ 2 = 1+8*strength J g*sin x^2 := by
    rw [freq_sq J hg.le,band,waveNumber,strength]
    ring
  have k := dressing_sum ht h.sin_pos.ne' hp rel
  have q : Quantized J x (freq J g x) (d*dressing x (freq J g x)) := by
    rw [quantized_iff h.sin_pos.ne' h.cos_pos hp]
    exact ⟨n,by rw [Int.cast_natCast]; exact h.branch⟩
  refine ⟨_,k.1,k.2,q,by rw [mul_neg]; exact q.neg,?_⟩
  rw [charge_sign,charge,scale,energy]
  norm_num
  have hs := h.sin_pos
  field_simp
  ring

end
end Theory.PlaneWave.Bethe
