import math.PauliShell
import math.ContinuousSpin

/-!
# Infinitesimal coordinates of the lifted light-ray stabilizer
-/
namespace Theory.ContinuousGenerators
open MeasureTheory Filter SpinLittle ContinuousSpin PauliLubanski Matrix
open scoped ContinuousSpin ComplexConjugate Topology InnerProductSpace
noncomputable section

open scoped Matrix.Norms.Operator

def tangent (a b c : ℝ) : Mat := a • A + b • B + c • Jz

def path (a b c t : ℝ) : Light := move (a*t) (b*t) (c*t)

def acceleration : Mat := !![1,0,0,-1; 0,0,0,0; 0,0,0,0; 1,0,0,-1]

def transverse : Mat := diagonal ![0,1,1,0]

theorem shift_expansion (a b t : ℝ) : Gauge.shiftFrame (a*t) (b*t) =
    1 + t • (a • A + b • B) + (t^2 * ((a^2+b^2)/2)) • acceleration := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gauge.shiftFrame,acceleration,A,B,Jx,Jy,Kx,Ky,lie] <;> ring

theorem turn_expansion (c t : ℝ) :
    Wigner.rotZ (c*t) = 1 + Real.sin (c*t) • Jz + (Real.cos (c*t) - 1) • transverse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Wigner.rotZ,transverse,Jz,lie]

theorem shift_rate (a b : ℝ) : HasDerivAt (fun t => Gauge.shiftFrame (a*t) (b*t))
    (a • A + b • B) 0 := by
  simp_rw [shift_expansion]
  have u := (hasDerivAt_const (0:ℝ) (1:Mat)).add
    ((hasDerivAt_id' (0:ℝ)).smul_const (a • A + b • B))
  have v := (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const ((a^2+b^2)/2)).smul_const acceleration
  simpa using! u.add v

theorem rotation_rate (c : ℝ) : HasDerivAt (fun t => Wigner.rotZ (c*t)) (c • Jz) 0 := by
  simp_rw [turn_expansion]
  have d := (hasDerivAt_id' (0:ℝ)).const_mul c
  have u := (hasDerivAt_const (0:ℝ) (1:Mat)).add (d.sin.smul_const Jz)
  have v := (d.cos.sub_const 1).smul_const transverse
  simpa using! u.add v

theorem projected_rate (a b c : ℝ) :
    HasDerivAt (fun t => Helicity.mat (down (path a b c t))) (tangent a b c) 0 := by
  simp_rw [path,down_move,Helicity.mat_move,Wigner.planeMotion]
  refine ((shift_rate a b).fun_mul (rotation_rate c)).congr_deriv ?_
  rw [turn_expansion,shift_expansion]
  simp [tangent]

theorem entries {X : Mat} (h : Stabilizes ray X) (i j : Fin 4) :
    sign j * X j i + sign i * X i j = 0 := by
  have q := h.2 (e i) (e j)
  have symm (x y) : pair x y = pair y x := by rw [pair_eq,pair_eq]; ring
  rw [symm (e i),pair_e,pair_e] at q
  simpa [e,mulVec,dotProduct,Pi.single_apply] using q

theorem along {X : Mat} (h : Stabilizes ray X) (i : Fin 4) :
    X i 0 + X i 3 = 0 := by
  simpa [ray,mulVec,dotProduct,Fin.sum_univ_four] using congrFun h.1 i

set_option maxHeartbeats 600000 in
theorem decompose {X : Mat} (h : Stabilizes ray X) :
    X = tangent (-(X 0 1)) (-(X 0 2)) (X 2 1) := by
  have p := entries h 0 0
  have q := entries h 1 1
  have w := entries h 2 2
  have f := entries h 0 1
  have g := entries h 0 2
  have k := entries h 0 3
  have l := entries h 1 2
  have m := entries h 1 3
  have n := entries h 2 3
  have d := along h 0
  have d₁ := along h 1
  have d₂ := along h 2
  have d₃ := along h 3
  simp [sign] at p q w f g k l m n
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tangent,A,B,Jx,Jy,Jz,Kx,Ky,lie] <;> linarith


end
end Theory.ContinuousGenerators
