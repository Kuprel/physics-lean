import math.BulkTransport

/-!
# Reflection positivity for the continuum Schwartz fields

The polynomial algebra uses arbitrary real Schwartz tests vanishing
at negative times. There is no upper bound on their time support.
At the far wall of an even torus the signed coordinate can disagree
with the reflected coordinate. The Schwartz tail removes that error.
-/
namespace Theory.PlaneReflection
open QuarticLattice MassiveGreen Finset Filter Topology
open BulkDistribution BulkTransport BulkSymmetry BulkState
open TorusReflection QuarticReflection

open scoped Fin.CommRing
noncomputable section
variable {n : ℕ} {t : ℝ}

def θ : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

def reflect : Test →L[ℝ] Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ θ

theorem local_flip (i : Site n) (p : 2*‖point i‖ < (n:ℝ)+1) :
    point (flip n i) = θ (point i) := by
  have h : 2*|coord i.1| < (n:ℝ)+1 := by
    rw [Prod.norm_def,Real.norm_eq_abs] at p
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) p
  rw [location] at h
  have a : index (-i.1) = -index i.1 := by
    have q := interior (n := n) (-index i.1) (by
      rw [Int.cast_neg,neg_mul,abs_neg]; exact h)
    rwa [Int.cast_neg,BulkTransport.cast] at q
  change (coord (-i.1),coord i.2) = (-coord i.1,coord i.2)
  rw [location,a,Int.cast_neg,neg_mul,location i.1]

abbrev FutureTest := {f : Test // ∀ x : Plane, x.1 < 0 → f x = 0}
abbrev Poly := MvPolynomial FutureTest ℝ

theorem half (i : Half n) : coord (other i).1 < 0 := by
  have u := i.property
  change i.val.1.val < (-i.val.1).val at u
  have k : i.val.1 ≠ 0 := by intro e; simp [e] at u
  rw [Fin.val_neg,ite_eq_right k] at u
  have h := i.val.1.isLt
  have z : 0 < i.val.1.val := Nat.pos_of_ne_zero (fun e => k (Fin.ext e))
  change coord (-i.val.1) < 0
  rw [coord,Fin.val_neg,ite_eq_right k,ite_eq_right (by omega)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast (show
    0 < (n+1)*(n+1)-((n+1)*(n+1)-i.val.1.val) by omega))) (spacing_pos n)

/-- Exchange the two axes, including their bond directions. -/
def axes : Motion where
  p n := Equiv.prodComm _ _
  iso n i j := by
    let p : Equiv.Perm (Site n) := Equiv.prodComm _ _
    let b := p.prodCongr (Equiv.swap (0:Fin 2) 1)
    have a (e : Site n × Fin 2) (k : Site n) :
        gradient n (b e) (p k) = gradient n e k := by
      have y : neighbor (p e.1) (Equiv.swap (0:Fin 2) 1 e.2) = p (neighbor e.1 e.2) := by
        obtain ⟨z,d⟩ := e
        fin_cases d <;> simp [neighbor,p]
      simp only [QuarticLattice.gradient,Matrix.of_apply,
        show b e = (p e.1,Equiv.swap (0:Fin 2) 1 e.2) from rfl,y,Equiv.apply_eq_iff_eq]
    change precision n 1 (p i) (p j) = _
    simp only [precision,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,
      Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial]
    congr 1
    rw [← Equiv.sum_comp b (fun e => gradient n e (p i) * gradient n e (p j))]
    exact sum_congr rfl fun e _ => by rw [a,a]

def swap : Test →L[ℝ] Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

end
end Theory.PlaneReflection
