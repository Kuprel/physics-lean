import FromAxioms.Monopole

/-!
# A moving frame for the past light cone in three space dimensions

Use units c = 1 and the signature (+,−,−,−). The vector b is the
azimuthal unit tangent without any division by sin θ at the poles.
-/
namespace FromAxioms.Retarded
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real
open scoped ContDiff

abbrev Event := ℝ × Space
abbrev Scalar := Event → ℝ
def T : Event := (1,0)
def X : Event := (0,![1,0,0])
def Y : Event := (0,![0,1,0])
def Z : Event := (0,![0,0,1])

def shift (p : Plane) : Event := (0,sphere.pos p)
def a (p : Plane) : Event := (0,sphere.lat p)
def b (p : Plane) : Event := (0,![-sin p.2,cos p.2,0])
def equator (p : Plane) : Event := (0,![cos p.2,sin p.2,0])
def onCone (x : Event) (r : ℝ) (p : Plane) : Event := x + r • (shift p - T)

theorem eq_xy (p : Plane) : equator p = cos p.2 • X + sin p.2 • Y := by
  ext i <;> first | (fin_cases i <;> simp [equator,X,Y]) | simp [equator,X,Y]
theorem b_xy (p : Plane) : b p = -sin p.2 • X + cos p.2 • Y := by
  ext i <;> first | (fin_cases i <;> simp [b,X,Y]) | simp [b,X,Y]
theorem shift_eq (p : Plane) : shift p = sin p.1 • equator p + cos p.1 • Z := by
  ext i <;> first | (fin_cases i <;> simp [shift,sphere,equator,Z]) | simp [shift,equator,Z]
theorem a_eq (p : Plane) : a p = cos p.1 • equator p - sin p.1 • Z := by
  ext i <;> first | (fin_cases i <;> simp [a,sphere,equator,Z]) | simp [a,equator,Z]

theorem rotation (L : Event →L[ℝ] Event →L[ℝ] ℝ) (u v : Event) (c s : ℝ) (h : c^2+s^2=1) :
    L (c • u + s • v) (c • u + s • v) +
    L (-s • u + c • v) (-s • u + c • v) = L u u + L v v := by
  simp [map_add,map_smul]
  linear_combination (L u u + L v v) * h

theorem frame (L : Event →L[ℝ] Event →L[ℝ] ℝ) (p : Plane) :
    L (shift p) (shift p) + L (a p) (a p) + L (b p) (b p) = L X X + L Y Y + L Z Z := by
  have h₁ := rotation L X Y (cos p.2) (sin p.2) (cos_sq_add_sin_sq _)
  rw [← eq_xy,← b_xy] at h₁
  have h₂ := rotation L Z (equator p) (cos p.1) (sin p.1) (cos_sq_add_sin_sq _)
  rw [add_comm (cos p.1 • Z),← shift_eq,add_comm (-sin p.1 • Z),neg_smul,
    ← sub_eq_add_neg,← a_eq] at h₂
  linarith

theorem smooth_shift : ContDiff ℝ ∞ shift := by
  unfold shift
  refine contDiff_const.prodMk (contDiff_pi.mpr ?_)
  intro i
  fin_cases i <;> simp [sphere] <;> fun_prop


theorem smooth_a : ContDiff ℝ ∞ a := by
  unfold a
  refine contDiff_const.prodMk (contDiff_pi.mpr ?_)
  intro i
  fin_cases i <;> simp [sphere] <;> fun_prop

theorem smooth_b : ContDiff ℝ ∞ b := by
  unfold b
  refine contDiff_const.prodMk (contDiff_pi.mpr ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem step_theta (s t : ℝ) :
    HasDerivAt (fun z => shift (z,t)) (a (s,t)) s := by
  exact (hasDerivAt_const _ (0:ℝ)).prodMk (sphere.ds s t)

theorem step_phi (s t : ℝ) :
    HasDerivAt (fun z => shift (s,z)) (sin s • b (s,t)) t := by
  have h : sin s • b (s,t) = ((0:ℝ),sphere.lon (s,t)) := by
    ext i <;> first | (fin_cases i <;> simp [sphere,b]) | simp [b]
  rw [h]
  exact (hasDerivAt_const _ (0:ℝ)).prodMk (sphere.dt s t)

theorem turn_theta (s t : ℝ) :
    HasDerivAt (fun z => a (z,t)) (-shift (s,t)) s := by
  simp only [a_eq,shift_eq]
  have h := ((hasDerivAt_cos s).smul_const (equator (s,t))).sub
    ((hasDerivAt_sin s).smul_const Z)
  convert h using 1 <;> first | rfl | module

theorem turn_phi (s t : ℝ) :
    HasDerivAt (fun z => b (s,z)) (-equator (s,t)) t := by
  simp only [b_xy,eq_xy]
  have h := ((hasDerivAt_sin t).neg.smul_const X).add ((hasDerivAt_cos t).smul_const Y)
  convert h using 1 <;> first | rfl | module

theorem decompose (p : Plane) : equator p = sin p.1 • shift p + cos p.1 • a p := by
  rw [shift_eq,a_eq,smul_add,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul]
  calc
    _ = (sin p.1 ^ 2 + cos p.1 ^ 2) • equator p := by rw [sin_sq_add_cos_sq,one_smul]
    _ = _ := by module

theorem cone_s (x : Event) (r s t : ℝ) :
    HasDerivAt (fun z => onCone x r (z,t)) (r • a (s,t)) s :=
  (((step_theta s t).sub_const T).const_smul r).const_add x

theorem cone_t (x : Event) (r s t : ℝ) :
    HasDerivAt (fun z => onCone x r (s,z)) (r • sin s • b (s,t)) t :=
  (((step_phi s t).sub_const T).const_smul r).const_add x


end
end FromAxioms.Retarded
