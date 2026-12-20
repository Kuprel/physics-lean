import math.ThermalOrbit
import math.ThermalEntropy

/-!
# The rotating example from actual occupied states

At each positive integral scale the energy window is centered exactly
on the displayed state's two eigenvalues. The limiting entropy per
unit scale is 12π, and the limiting coefficient of horizon length is 1/4.
-/
namespace Theory.ThermalCircle.Orbit
noncomputable section
set_option autoImplicit false
open Real Filter Topology BTZQuotient

def incoming (s : ℕ) := member (4*s^2) (s^2)

def arrangements (s : ℕ) :=
  window (by decide : 0 < 48) (ThermalCircle.plus 48 (incoming s))
    (ThermalCircle.minus 48 (incoming s))

theorem target (s : ℕ) :
    arrangements s = window (by decide : 0 < 48) ((s:ℝ)^2*4) ((s:ℝ)^2*1) := by
  simp only [arrangements,incoming,(charges _ _).1,(charges _ _).2,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one,mul_comm (4:ℝ)]

theorem centered (s : ℕ) : incoming s ∈ arrangements s := by
  rw [target,window,Set.mem_ofPred_eq,incoming,(charges _ _).1,(charges _ _).2]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one,mul_comm (4:ℝ),
    sub_self,abs_zero,spread,CardyCount.width]
  constructor <;> positivity

theorem limit :
    Tendsto (fun s : ℕ => log ((arrangements s).ncard : ℝ) / s) atTop (𝓝 (12*π)) := by
  have a := (microscopic (by decide : 0 < 48) (by norm_num : (0:ℝ) < 4) one_pos).2
  rw [growth,show (↑(48:ℕ):ℝ)*4/12 = 4^2 by norm_num,
    show (↑(48:ℕ):ℝ)*1/12 = 2^2 by norm_num,Real.sqrt_sq (by norm_num),
    Real.sqrt_sq (by norm_num),show 2*π*(4+2) = 12*π by ring] at a
  simp_rw [target]
  exact a.comp tendsto_natCast_atTop_atTop

theorem quarter :
    Tendsto (fun s : ℕ => log ((arrangements s).ncard : ℝ) / (2*π*(24*s))) atTop
      (𝓝 (1/4)) := by
  have a := limit.div_const (2*π*24)
  rw [show 12*π/(2*π*24) = 1/4 by field_simp; ring] at a
  apply a.congr'
  exact Eventually.of_forall fun s => by dsimp only; rw [div_div]; ring

theorem heat (s : ℕ) (hs : 0 < s) :
    BTZHeat.thermal 16 1 (24*s) (8*s) = 12*π*s := by
  have a : |8*(s:ℝ)| < 24*(s:ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  rw [BTZHeat.circumference (by norm_num) one_pos a]
  ring

theorem lapse {r : ℝ} (h : 0 < r) :
    BTZ.lapse 16 1 (5/16) 3 r = (r^2-24^2)*(r^2-8^2)/(256*r^2) := by
  have a : Radii 16 1 (5/16) 3 24 8 := by constructor <;> norm_num
  rw [a.factor (by norm_num) one_pos h]
  norm_num

/-- With a positive change c of the time unit, the maximum radial
speed is multiplied by c. The zeros of this speed stay fixed. -/
theorem fastest {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IsGreatest {w : ℝ | ∃ ω, Future 16 1 (5/16) 3 r c w ω}
      (c * ((r^2-24^2)*(r^2-8^2)/(256*r^2)/2)) := by
  rw [← lapse hr]
  constructor
  · refine ⟨4*1*3*c/r^2,hc.le,fun h => (hc.ne' h).elim,?_⟩
    rw [cone _ _ _ _ _ _ _ hr,sub_self]
    exact le_of_eq (by ring)
  rintro _ ⟨_,h⟩
  exact h.radial hr

theorem causal (s : ℕ) (r : ℝ) :
    Escapes 16 1 (5*(s:ℝ)^2/16) (3*(s:ℝ)^2) r ↔ 24*s < r := by
  have a := (family s).escape_iff (r := r) (by norm_num) one_pos
  simpa only [mass,angular,show 4*(s:ℝ)^2 + (s:ℝ)^2 = 5*(s:ℝ)^2 by ring,
    show 4*(s:ℝ)^2 - (s:ℝ)^2 = 3*(s:ℝ)^2 by ring] using a

end
end Theory.ThermalCircle.Orbit
