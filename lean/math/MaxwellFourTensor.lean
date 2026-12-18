import math.MaxwellHodge

/-!
# Reconstructing the four-dimensional field, including the conformal factor

The convention is positive time signature. The spatial block is the
matrix for cross product by B, so F₁₂ = −B³.
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

abbrev Four := Unit ⊕ Index
abbrev Tensor := Matrix Four Four ℝ
def timeIdx : Four := inl ()
abbrev spaceIdx (i : Index) : Four := inr i

def lowered (e b : Space) : Tensor :=
  fromBlocks 0 (replicateRow Unit e) (-(replicateCol Unit e)) (areaMatrix b)

def split (P : Mat) : Tensor := fromBlocks 1 0 0 (-P)

def spacetime (l : ℝ) (Z : Mat) := l • split (metric Z)

def inverse (l : ℝ) (Z W : Mat) := l⁻¹ • split (dual Z W)

def densityFactor (g : Tensor) := √(-g.det)

def densitize (g q F : Tensor) := densityFactor g • (q * F * qᵀ)

theorem skew_lowered (e b) : (lowered e b)ᵀ = -lowered e b := by
  rw [lowered,fromBlocks_transpose,transpose_neg,transpose_replicateCol,
    transpose_replicateRow,area_skew,transpose_zero]
  ext (i|i) (j|j) <;> simp

theorem time_space (e b i) : lowered e b timeIdx (spaceIdx i) = e i := rfl

theorem space_time (e b i) : lowered e b (spaceIdx i) timeIdx = -e i := rfl

theorem space_space (e b i j) :
    lowered e b (spaceIdx i) (spaceIdx j) = (unit i ⨯₃ b) j := rfl

theorem magnetic (e b) (i : Index) :
    lowered e b (spaceIdx (i+2)) (spaceIdx (i+1)) = b i := by
  rw [space_space]
  fin_cases i <;> simp [cross_apply,unit]

theorem split_inverse {Z W : Mat} (h : Z * W = 1) {l : ℝ} (hl : l ≠ 0) :
    spacetime l Z * inverse l Z W = 1 := by
  rw [spacetime,inverse,smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hl,
    one_smul,split,split,fromBlocks_multiply]
  simp [inverse_metric h]

theorem split_volume {Z W : Mat} (h : Z * W = 1) (l : ℝ) :
    densityFactor (spacetime l Z) = l^2 * (Z.det⁻¹ ^ 2) := by
  rw [densityFactor,spacetime,det_smul,split,det_fromBlocks_zero₂₁,det_neg,metric_det h,det_one]
  rw [show Fintype.card Four = 4 by decide,show Fintype.card Index = 3 by decide]
  convert Real.sqrt_sq (mul_nonneg (sq_nonneg l) (sq_nonneg (Z.det⁻¹))) using 2
  ring

theorem conformal {Z W : Mat} (h : Z * W = 1) {l : ℝ} (hl : l ≠ 0) (F : Tensor) :
    densitize (spacetime l Z) (inverse l Z W) F =
      (Z.det⁻¹ ^ 2) • (split (dual Z W) * F * (split (dual Z W))ᵀ) := by
  rw [densitize,split_volume h,inverse,transpose_smul,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
  congr 1
  field_simp

theorem split_raise (P : Mat) (e b : Space) :
    split P * lowered e b * (split P)ᵀ =
      fromBlocks 0 (replicateRow Unit (-(P *ᵥ e))) (replicateCol Unit (P *ᵥ e))
        (P * areaMatrix b * Pᵀ) := by
  have m : P * replicateCol Unit e = replicateCol Unit (P *ᵥ e) := by
    ext i j
    rfl
  have n : replicateRow Unit e * Pᵀ = replicateRow Unit (P *ᵥ e) := by
    simpa [transpose_mul] using congrArg Matrix.transpose m
  rw [split,lowered,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp [m,n]
  rfl

theorem density_field {Z W : Mat} (h : Z * W = 1) {l : ℝ} (hl : l ≠ 0) (D B : Space) :
    densitize (spacetime l Z) (inverse l Z W) (lowered (gram Z *ᵥ D) B) =
      lowered (-D) (gram Z *ᵥ B) := by
  rw [conformal h hl,split_raise,fromBlocks_smul,raise_magnetic h,smul_zero,
    ← replicateRow_smul,← replicateCol_smul,smul_neg,raise_electric h,lowered]
  simp
  ext i j
  exact (neg_neg _).symm

theorem flux_injective {Z W : Mat} (h : Z * W = 1) {D B D' B' : Space}
    (he : lowered (gram Z *ᵥ D) B = lowered (gram Z *ᵥ D') B') :
    D = D' ∧ B = B' := by
  have e : gram Z *ᵥ D = gram Z *ᵥ D' := funext fun i =>
    congrArg (fun F : Tensor => F timeIdx (spaceIdx i)) he
  constructor
  · exact (raise_electric h D).symm.trans ((congrArg (fun v =>
      (Z.det⁻¹ ^ 2) • (dual Z W *ᵥ v)) e).trans (raise_electric h D'))
  ext i
  rw [← magnetic (gram Z *ᵥ D) B i,he,magnetic]


def electricCovector (F : Tensor) : Space := fun i => F timeIdx (spaceIdx i)
def magneticFlux (F : Tensor) : Space := fun i => F (spaceIdx (i+2)) (spaceIdx (i+1))
def electricFlux (Z W : Mat) (F : Tensor) : Space :=
  (Z.det⁻¹ ^ 2) • (dual Z W *ᵥ electricCovector F)

theorem lower_all {F : Tensor} (hs : Fᵀ = -F) :
    lowered (electricCovector F) (magneticFlux F) = F := by
  have h (i j : Four) : -F i j = F j i := (congrFun (congrArg (· i) hs) j).symm
  have d (i) : F i i = 0 := by linarith [h i i]
  ext (i|i) (j|j)
  · cases i; cases j
    exact (d _).symm
  · cases i; rfl
  · cases j; exact h _ _
  rw [show lowered (electricCovector F) (magneticFlux F) (inr i) (inr j) = _ from
    space_space _ _ i j]
  fin_cases i <;> fin_cases j <;>
    simp [unit,cross_apply,magneticFlux,spaceIdx,show (2:Index)+1=0 from rfl,
      show (2:Index)+2=1 from rfl,show (1:Index)+2=0 from rfl,show (1:Index)+1=2 from rfl,d,h]

theorem reconstruct {Z W : Mat} (h : Z * W = 1) {F : Tensor} (hs : Fᵀ = -F) :
    lowered (gram Z *ᵥ electricFlux Z W F) (magneticFlux F) = F := by
  rw [electricFlux,← smul_mulVec, mulVec_mulVec,mul_eq_one_comm.mp (dual_weight h),
    one_mulVec,lower_all hs]

end
end Theory.CurvedMaxwell
