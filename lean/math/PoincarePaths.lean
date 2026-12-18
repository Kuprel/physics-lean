import math.PoincareDifferential
import math.PoincareCocycle

/-!
# One-parameter subgroups for the ten real Poincaré generators

Rotations have spinor tangents −iσ/2, boosts have tangents −σ/2, and the
four translations use the coordinate vectors. This fixes the signs of
the infinitesimal action independently of the commutator table.
-/
namespace Theory.PoincareDomain
open SpinFrame SpinPoincare SharpMass Matrix PoincareCocycle Gen
open NormedSpace (exp)
open Complex (I)
open scoped Matrix.Norms.Operator ContDiff Topology
noncomputable section

theorem entry_rate {f : ℝ → Mat} {A : Mat} {u : ℝ} (h : HasDerivAt f A u)
    (i j : Fin 2) : HasDerivAt (fun s => f s i j) (A i j) u :=
  ((Matrix.entryLinearMap ℝ ℂ i j : Mat →ₗ[ℝ] ℂ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt u h

theorem det_exp (A : Mat) (h : A.trace = 0) (t : ℝ) : (exp (t • A)).det = 1 := by
  have h₀ : A 1 1 = -A 0 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have hd (u : ℝ) : HasDerivAt (fun s : ℝ => (exp (s • A)).det) 0 u := by
    have he := entry_rate (hasDerivAt_exp_smul_const' A u)
    simp_rw [det_fin_two]
    refine (((he 0 0).fun_mul (he 1 1)).sub ((he 0 1).fun_mul (he 1 0))).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h₀]
    ring
  simpa using is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0

def rotationBoost (A : Mat) (h : A.trace = 0) : Path where
  curve t := ⟨0,⟨exp (t • A), det_exp A h t⟩⟩
  tangent := (0,A)
  zero := Motion.ext rfl (Subtype.ext (by change exp ((0:ℝ) • A) = (1 : Mat); simp))
  rate := by
    have hd : HasDerivAt (fun s : ℝ => exp (s • A)) A 0 := by
      simpa using! hasDerivAt_exp_smul_const A (0 : ℝ)
    exact (hasDerivAt_const (0:ℝ) (0:Four)).prodMk hd

theorem rotationBoost_add (A : Mat) (h : A.trace = 0) (s t : ℝ) :
    (rotationBoost A h).curve (s+t) = (rotationBoost A h).curve s * (rotationBoost A h).curve t := by
  refine Motion.ext ?_ (Subtype.ext ?_)
  · change (0:Four) = 0 + _ *ᵥ (0:Four)
    rw [mulVec_zero, add_zero]
  · change exp ((s+t) • A) = exp (s • A) * exp (t • A)
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

def shift (p : Four) : Path where
  curve t := MomentumSpectrum.translate (t • p)
  tangent := (p,0)
  zero := Motion.ext (zero_smul ℝ p) rfl
  rate := by
    have hd : HasDerivAt (fun t : ℝ => t • p) p 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const p
    exact hd.prodMk (hasDerivAt_const (0:ℝ) (1:Mat))

theorem shift_add (p : Four) (s t : ℝ) :
    (shift p).curve (s+t) = (shift p).curve s * (shift p).curve t := by
  refine Motion.ext ?_ (one_mul (1:Spinor)).symm
  change (s+t) • p = s • p + spinFrames 1 *ᵥ (t • p)
  rw [map_one,one_mulVec,add_smul]

def basis : Gen → Path
  | Rx => rotationBoost !![0, -I/2; -I/2, 0] (by simp [trace, Fin.sum_univ_two])
  | Ry => rotationBoost !![0, -1/2; 1/2, 0] (by simp [trace, Fin.sum_univ_two])
  | Rz => rotationBoost !![-I/2, 0; 0, I/2] (by simp [trace, Fin.sum_univ_two]; ring)
  | Bx => rotationBoost !![0, -1/2; -1/2, 0] (by simp [trace, Fin.sum_univ_two])
  | By => rotationBoost !![0, I/2; -I/2, 0] (by simp [trace, Fin.sum_univ_two])
  | Bz => rotationBoost !![-1/2, 0; 0, 1/2] (by simp [trace, Fin.sum_univ_two]; ring)
  | T => shift ![1,0,0,0]
  | X => shift ![0,1,0,0]
  | Y => shift ![0,0,1,0]
  | Z => shift ![0,0,0,1]

theorem subgroup (i : Gen) (s t : ℝ) :
    (basis i).curve (s+t) = (basis i).curve s * (basis i).curve t := by
  cases i <;> rw [basis] <;> first | apply rotationBoost_add | apply shift_add

def axis (i : Gen) := (basis i).tangent

end
end Theory.PoincareDomain
