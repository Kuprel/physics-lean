import math.BMNBetheBand

/-!
# The finite-charge energy through the first phase-dependent coefficient
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def thirdCoeff (J n : ℕ) (d : ℝ) :=
  let c := cos (angle J n)^2
  firstCoeff J n^3 * (1/8 + c*(3/4+c/2-d/2)/((J:ℝ)+1)
    + c*(5/2*c-3/4)/((J:ℝ)+1)^2)

def Cubic (J n : ℕ) (f : ℝ → ℝ) (c : ℝ) :=
  Expansion f (firstCoeff J n) (secondCoeff J n) ∧
    Tendsto (fun g => (f g-quadratic J n g)/g^3) (𝓝[>] 0) (𝓝 c)

theorem algebra (J n : ℕ) (d : ℝ) :
    bandSecond J n d - firstCoeff J n * secondCoeff J n/2 = thirdCoeff J n d := by
  have h : mixSlope (angle J n) = 2*cos (angle J n)^2-1 := by
    rw [mixSlope]
    linarith [sin_sq_add_cos_sq (angle J n)]
  simp only [bandSecond,acceleration,h,velocity,displacement,mix,thirdCoeff,secondCoeff,firstCoeff]
  field_simp
  ring

theorem cubic_unique {J n : ℕ} {f : ℝ → ℝ} {c b : ℝ} (h : Cubic J n f c) (k : Cubic J n f b) :
    c = b := tendsto_nhds_unique h.2 k.2

theorem level_cubic {J n : ℕ} {d : ℝ} (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    Cubic J n (fun g => level J n g d - 2) (thirdCoeff J n d) := by
  have a := level_weak hn h hd
  have c := shell_ratio hn h hd
  have t := (band_expansion hn h hd).add (c.mul c).neg
  rw [show displacement J n*velocity J (angle J n)+
      -(firstCoeff J n/2*(firstCoeff J n/2)) = secondCoeff J n by
        linear_combination contact J n,
    show bandSecond J n d + -(secondCoeff J n/2*(firstCoeff J n/2)+
      firstCoeff J n/2*(secondCoeff J n/2)) = thirdCoeff J n d by
        linear_combination algebra J n d] at t
  refine ⟨a,t.rate.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  have k := freq_sq J hg.le (branchRoot J n d g)
  change _ = (2*onShell J n d g-2-quadratic J n g)/g^3
  rw [quadratic]
  field_simp
  unfold onShell
  linear_combination -k

theorem third_diff (J n : ℕ) (d e : ℝ) :
    thirdCoeff J n d - thirdCoeff J n e =
      (e-d)*firstCoeff J n^3*cos (angle J n)^2/(2*((J:ℝ)+1)) := by
  unfold thirdCoeff
  field_simp
  ring

theorem cubic_gap {J n : ℕ} (hn : 0 < n) (h : 2*n ≤ J) :
    Tendsto (fun g => (level J n g 0-level J n g 1)/g^3) (𝓝[>] 0)
      (𝓝 (firstCoeff J n^3*cos (angle J n)^2/(2*((J:ℝ)+1)))) := by
  have t := (level_cubic hn h (left_mem_Icc.mpr zero_le_one)).2.sub
    (level_cubic hn h (right_mem_Icc.mpr zero_le_one)).2
  rw [third_diff,sub_zero,one_mul] at t
  apply t.congr
  intro g
  rw [← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]

end
end Theory.PlaneWave.Bethe
