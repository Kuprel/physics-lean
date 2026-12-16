import FromAxioms.KerrVacuum

/-!
# The outer Kerr horizon

In geometrized units M > 0 and a = J/M. The two radii are the largest
positive zeros of the squared normal dr and the squared stationary field,
respectively. The raised normal determines the Killing generator with time
component one. Its covariant acceleration gives κ, including at extremality.
The area is integrated in the coordinates y = cos θ and φ. The two poles
are omitted from this chart and do not affect the integral.
-/
namespace FromAxioms.KerrHorizon
open KerrChart KerrChart.Axis MeasureTheory
noncomputable section
variable {M a r y : ℝ}

def outer (M a : ℝ) := M + Real.sqrt (M^2-a^2)
def limit (M a y : ℝ) := M + Real.sqrt (M^2-a^2*y^2)
def angular (a r : ℝ) := a/disk a r
def gravity (M a r : ℝ) := (r-M)/disk a r

theorem positive (hM : 0 < M) (a : ℝ) : 0 < outer M a := by unfold outer; positivity

theorem root (ha : |a| ≤ M) : delta M a (outer M a) = 0 := by
  have he := Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2))
  unfold delta disk outer
  nlinarith

theorem max_root (he : delta M a r = 0) : r ≤ outer M a := by
  have h : M^2-a^2 = (r-M)^2 := by unfold delta disk at he; linarith
  rw [outer,h,Real.sqrt_sq_eq_abs]
  linarith [le_abs_self (r-M)]

theorem horizon (hM : 0 < M) (ha : |a| ≤ M) (y : ℝ) :
    IsGreatest {r : ℝ | 0 < r ∧ inverse M a radial radial r y = 0} (outer M a) := by
  refine ⟨⟨positive hM a, by simp [inverse,root ha]⟩,?_⟩
  rintro x ⟨hx,he⟩
  have hp : sigma a x y ≠ 0 := by unfold sigma; positivity
  exact max_root ((div_eq_zero_iff.mp he).resolve_right hp)

theorem stationary (hM : 0 < M) (ha : |a| ≤ M) (hy : |y| ≤ 1) :
    IsGreatest {r : ℝ | 0 < r ∧ metric M a time time r y = 0} (limit M a y) := by
  have hb : |a*y| ≤ M := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans ha
  have he : limit M a y = outer M (a*y) := by rw [limit,outer,mul_pow]
  have eqn (x : ℝ) (hx : 0 < x) : metric M a time time x y = 0 ↔ delta M (a*y) x = 0 := by
    have hp : sigma a x y ≠ 0 := by unfold sigma; positivity
    rw [metric,sub_eq_zero,div_eq_iff hp,one_mul,delta,disk,mul_pow,sigma,sub_eq_zero,eq_comm]
  rw [he]
  exact ⟨⟨positive hM _,(eqn _ (positive hM _)).mpr (root hb)⟩,
    fun x h => max_root ((eqn x h.1).mp h.2)⟩


theorem regular (M : ℝ) (hr : 0 < r) (hy : |y| < 1) (i j : Axis) (n : ℕ∞) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => metric M a i j p.1 p.2) (r,y) := by
  have hp : r^2+a^2*y^2 ≠ 0 := by positivity
  have hs := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one y).mpr hy)).ne'
  cases i <;> cases j <;> simp only [metric,sigma,disk,sine] <;>
    fun_prop (disch := first | exact hp | exact hs)

theorem vacuum (M : ℝ) (hr : 0 < r) (hy : |y| < 1) (i j : Axis) :
    ricci M a i j r y = 0 :=
  KerrVacuum.vacuum M (by positivity)
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one y).mpr hy)).ne' i j

def generator (ω : ℝ) : Axis → ℝ
  | time => 1
  | az => ω
  | _ => 0

/-- Raising dr gives a positive multiple of ∂v + (a/D)∂φ. -/
theorem normal (hr : 0 < r) (he : delta M a r = 0) (y : ℝ) (i : Axis) :
    inverse M a i radial r y =
      disk a r / sigma a r y * generator (angular a r) i := by
  have hd : disk a r ≠ 0 := by unfold disk; positivity
  have hp : sigma a r y ≠ 0 := by unfold sigma; positivity
  cases i <;> simp [inverse,generator,he,angular]
  field_simp

def acceleration (M a ω : ℝ) (i : Axis) (r y : ℝ) :=
  sum4 fun j => sum4 fun k => gamma M a i j k r y * generator ω j * generator ω k

private theorem mass (hr : 0 < r) (he : delta M a r = 0) :
    M = (r^2 + a^2)/(2*r) := by
  rw [eq_div_iff (by positivity : 2*r ≠ 0)]
  unfold delta disk at he
  linarith

set_option maxHeartbeats 4000000 in
theorem surface_gravity (hr : 0 < r) (he : delta M a r = 0) (y : ℝ) (i : Axis) :
    acceleration M a (angular a r) i r y =
      gravity M a r * generator (angular a r) i := by
  rw [mass hr he]
  have hd : r^2+a^2 ≠ 0 := by positivity
  have hp : r^2+a^2*y^2 ≠ 0 := by positivity
  cases i <;> simp [acceleration,gravity,angular,generator,sum4,gamma,delta,disk,
    sine,sigma,diff] <;> field_simp <;> ring



def density (M a r y : ℝ) :=
  Real.sqrt (metric M a polar polar r y * metric M a az az r y -
    metric M a polar az r y ^ 2)

def area (M a r : ℝ) :=
  ∫ _φ in (0:ℝ)..2*Real.pi, ∫ y in Set.Ioo (-1:ℝ) 1, density M a r y

theorem section_density (hr : 0 < r) (he : delta M a r = 0) (hy : |y| < 1) :
    density M a r y = disk a r := by
  have hp : r^2+a^2*y^2 ≠ 0 := by positivity
  have hp' : r^2+y^2*a^2 ≠ 0 := by positivity
  have hs := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one y).mpr hy)).ne'
  rw [mass hr he,density]
  conv => rhs; rw [← Real.sqrt_sq (show 0 ≤ disk a r by unfold disk; positivity)]
  congr 1
  simp [metric,disk,sine,sigma]
  field_simp
  ring

theorem area_eq (hr : 0 < r) (he : delta M a r = 0) :
    area M a r = 4*Real.pi*disk a r := by
  unfold area
  have hh : Set.EqOn (density M a r) (fun _ => disk a r) (Set.Ioo (-1) 1) :=
    fun _ hy => section_density hr he (abs_lt.mpr hy)
  rw [setIntegral_congr_fun measurableSet_Ioo hh,setIntegral_const,Real.volume_real_Ioo,
    intervalIntegral.integral_const]
  norm_num
  ring

/-- Combine the results with a = J/M. All quantities use the same
positive outer root, with no division by the separation of the roots. -/
theorem kerr {J : ℝ} (hM : 0 < M) (hJ : |J/M| ≤ M) (hy : |y| < 1) :
    let a := J/M
    let R := outer M a
    let D := R^2+a^2
    (∀ i j, ricci M a i j R y = 0) ∧
    IsGreatest {x : ℝ | 0 < x ∧ inverse M a radial radial x y = 0} R ∧
    IsGreatest {x : ℝ | 0 < x ∧ metric M a time time x y = 0} (limit M a y) ∧
    (∀ i, inverse M a i radial R y = D / sigma a R y * generator (a/D) i) ∧
    area M a R = 4*Real.pi*D ∧
    (∀ i, acceleration M a (a/D) i R y = (R-M)/D * generator (a/D) i) :=
  ⟨vacuum M (positive hM _) hy, horizon hM hJ y, stationary hM hJ hy.le,
   normal (positive hM _) (root hJ) y, area_eq (positive hM _) (root hJ),
   surface_gravity (positive hM _) (root hJ) y⟩


end
end FromAxioms.KerrHorizon
