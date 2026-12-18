import math.AdSCylinderData

/-!
# The periodic Einstein metric and the boundary stress determine each other
-/
namespace Theory.AdSCylinder
open Theory.AdSBoundary Theory.AdSGravity Real
open scoped ContDiff Topology
noncomputable section

open Matrix
variable {L : ℝ}

def atBoundary (s : Global L) (z : Boundary) : ℝ × ℝ :=
  coefficients s (z.1,z.2,0)

def stressTensor (s : Global L) (z : Boundary) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := atBoundary s z
  !![b.1,b.2;b.2,b.1]

def metricTensor (s : Global L) (p : Cylinder) : Mat ℝ :=
  let b := coefficients s p
  bulk (exp p.2.2) b.1 b.2 L

def liftedMetric (s : Global L) :=
  bulk BTZ.radius s.val.val.1 s.val.val.2 L

def liftedStress (s : Global L) := AdSStress.stress s.val.val

theorem radial (hL : L ≠ 0) (s : Global L) (p : Cylinder) :
    coefficients s p = atBoundary s (p.1,p.2.1) := by
  obtain ⟨⟨x,t,q⟩,rfl⟩ := AngularCover.onto p
  rw [coefficients_lift]
  change _ = coefficients s (AngularCover.project (x,t,(0:ℝ)))
  rw [coefficients_lift]
  obtain ⟨a,b,_⟩ := (field_equations hL _ _).mp s.val.2
  exact Prod.ext (radial_constant a t x q 0) (radial_constant b t x q 0)

theorem stress_pull (s : Global L) (x t : ℝ) :
    stressTensor s (Circle.exp x,t) =
      (liftedStress s).map (fun f => f.val ![t,x]) := by
  have e : atBoundary s (Circle.exp x,t) = pairAt s.val.val (x,t,0) :=
    coefficients_lift s (x,t,0)
  simp only [stressTensor,e]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem metric_pull (s : Global L) (x t q : ℝ) :
    metricTensor s (Circle.exp x,t,q) =
      (liftedMetric s).map (fun f => value f ![t,q,x]) := by
  have e : coefficients s (Circle.exp x,t,q) = pairAt s.val.val (x,t,q) :=
    coefficients_lift s (x,t,q)
  simp only [metricTensor,e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [liftedMetric,bulk,AdSGravity.metric,BTZ.metric,BTZ.radius,AntiDeSitter.expCoord,
      pairAt,value] <;> exact Or.inl (Or.inl rfl)

theorem field_equation (s : Global L) :
    Vacuum BTZ.radius BTZ.reciprocal s.val.val.1 s.val.val.2 D L := s.val.2.1

theorem boundary_law (hL : L ≠ 0) (s : Global L) :
    AdSStress.Ward (liftedStress s) ∧
    AdSStress.HasStress L (liftedMetric s) (liftedStress s) :=
  ⟨AdSStress.ward_of_solution hL s.val,
    (AdSStress.has_stress_iff hL s.val _).mpr rfl⟩

/-- Smoothness in the angular covering charts, including across the
branch cut of any one argument function. -/
theorem smooth_metric (s : Global L) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun p : Cover => metricTensor s (AngularCover.project p) i j) := by
  have e (p : Cover) : metricTensor s (AngularCover.project p) i j =
      value (liftedMetric s i j) ![p.2.1,p.2.2,p.1] :=
    congrArg (fun m : Mat ℝ => m i j) (metric_pull s p.1 p.2.1 p.2.2)
  simp_rw [e]
  refine (Curvature.smooth_contDiff _).comp (f := fun p : Cover => ![p.2.1,p.2.2,p.1]) ?_
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem smooth_stress (s : Global L) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => stressTensor s (AngularCover.project p) i j) := by
  have e (p : ℝ × ℝ) : stressTensor s (AngularCover.project p) i j =
      (liftedStress s i j).val ![p.2,p.1] :=
    congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m i j) (stress_pull s p.1 p.2)
  simp_rw [e]
  refine (Curvature.smooth_contDiff _).comp (f := fun p : ℝ × ℝ => ![p.2,p.1]) ?_
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem metric_unique (s : Global L) (g : Cylinder → Mat ℝ)
    (h : ∀ x t q, g (Circle.exp x,t,q) =
      (liftedMetric s).map (fun f => value f ![t,q,x])) : g = metricTensor s := by
  funext z
  obtain ⟨⟨x,t,q⟩,rfl⟩ := AngularCover.onto z
  exact (h x t q).trans (metric_pull s x t q).symm

theorem stress_unique (s : Global L) (T : Boundary → Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ x t, T (Circle.exp x,t) = (liftedStress s).map (fun f => f.val ![t,x])) :
    T = stressTensor s := by
  funext z
  obtain ⟨⟨x,t⟩,rfl⟩ := AngularCover.onto z
  exact (h x t).trans (stress_pull s x t).symm

end
end Theory.AdSCylinder
