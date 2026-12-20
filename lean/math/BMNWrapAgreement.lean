import math.BMNWrapSpectrum
import math.BMNWrapSum

/-!
# Two finite-size calculations of the Konishi coefficient
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open ThreeLoop Filter Topology
variable {r : ℝ}

def asymptoticCoeff := -2820-288*BES.zetaSum 3

def stringCoeff := asymptoticCoeff + ∑' m, contribution m

def prediction (r g : ℝ) :=
  BES.level 2 1 g - 2 + r*(∑' m, contribution m)*(factor 2*g)^4

theorem asymptotic :
    Tendsto (fun g => ((BES.level 2 1 g - 2)-energy4 (factor 2*g))/(factor 2*g)^4)
      (𝓝[>] 0) (𝓝 asymptoticCoeff) := by
  have a := FourLoop.rational_short.add BES.shortest_shift
  rw [show -2820 + -288*BES.zetaSum 3 = asymptoticCoeff by rw [asymptoticCoeff]; ring] at a
  apply a.congr
  intro g
  ring

theorem coefficients_equal : stringCoeff = gaugeCoeff := by
  rw [stringCoeff,has_sum.tsum_eq,shift,gaugeCoeff,asymptoticCoeff]
  ring

theorem finite_size_effect (r : ℝ) :
    Tendsto (fun g => (prediction r g-gaugeEnergy (factor 2*g))/(factor 2*g)^4)
      (𝓝[>] 0) (𝓝 ((r-1)*shift)) := by
  have a := asymptotic.add_const (r*shift-gaugeCoeff)
  have c := coefficients_equal
  rw [stringCoeff,has_sum.tsum_eq] at c
  rw [show asymptoticCoeff+(r*shift-gaugeCoeff) = (r-1)*shift by linear_combination c] at a
  have p := factor_pos (show 0 < 2 by decide)
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  rw [prediction,gaugeEnergy,has_sum.tsum_eq]
  field_simp
  ring

theorem finite_size_iff (r : ℝ) :
    Tendsto (fun g => (prediction r g-gaugeEnergy (factor 2*g))/(factor 2*g)^4)
      (𝓝[>] 0) (𝓝 0) ↔ r = 1 := by
  have t := finite_size_effect r
  constructor
  · intro u
    exact sub_eq_zero.mp ((mul_eq_zero.mp (tendsto_nhds_unique t u)).resolve_right
      (shift_lt.trans (by norm_num : (-127:ℝ) < 0)).ne)
  rintro rfl
  simpa using t

theorem without_wrapping :
    Tendsto (fun g => (BES.level 2 1 g-2-gaugeEnergy (factor 2*g))/(factor 2*g)^4)
      (𝓝[>] 0) (𝓝 (-shift)) ∧ 127 < -shift := by
  refine ⟨?_,by linarith [shift_lt]⟩
  simpa only [prediction,zero_mul,add_zero,zero_sub,neg_one_mul] using finite_size_effect 0

/-- The gauge input is a list of chiral exchanges. The worldsheet inputs
are the asymptotic phase and the virtual momentum integrand. -/
theorem konishi (η : ℝ) :
    (∀ t b, Spectrum FourLoop.dressingValue (-4) η (BES.zetaSum 3) (BES.zetaSum 5) 1 t b ↔
      b = 0 ∨ b = gaugeEnergy t) ∧
    HasSum contribution (324+864*BES.zetaSum 3-1440*BES.zetaSum 5) ∧
    stringCoeff = -2496+576*BES.zetaSum 3-1440*BES.zetaSum 5 ∧
    Tendsto (fun g => (prediction 1 g-gaugeEnergy (factor 2*g))/(factor 2*g)^4)
      (𝓝[>] 0) (𝓝 0) :=
  ⟨physical_spectrum η,has_sum,coefficients_equal,(finite_size_iff 1).mpr rfl⟩

end
end Theory.PlaneWave.Wrapping
