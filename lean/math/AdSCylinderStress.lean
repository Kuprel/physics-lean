import math.AdSCylinderMetric

/-!
# The global metric and the periodic Ward stress
-/
namespace Theory.AdSCylinder
open Theory.AdSBoundary Theory.AdSGravity Real
open scoped ContDiff Topology
noncomputable section

variable {L : ℝ}

/-- Smooth boundary stresses in angular coordinates with the cylinder
identification, including every component. -/
def PeriodicStress (T : AdSStress.Tensor) : Prop :=
  ∀ t x i j, (T i j).val ![t,x+2*π] = (T i j).val ![t,x]

abbrev Stresses := {T : AdSStress.Stresses // PeriodicStress T.val}

theorem stress_periodic (s : Global L) : PeriodicStress (liftedStress s) := by
  intro t x i j
  have e : Circle.exp (x+2*π) = Circle.exp x :=
    Circle.exp_eq_exp.mpr ⟨1,by simp⟩
  have a := stress_pull s (x+2*π) t
  rw [e,stress_pull] at a
  exact congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m i j) a.symm

theorem periodic_inverse (hL : L ≠ 0) (T : Stresses) :
    Invariant ((AdSStress.stressEquiv hL).symm T.val) := by
  rintro ⟨t,q⟩ x
  exact Prod.ext (T.2 t x 0 0) (T.2 t x 0 1)

def stressCorrespondence (hL : L ≠ 0) : Global L ≃ Stresses where
  toFun s := ⟨AdSStress.stressEquiv hL s.val,stress_periodic s⟩
  invFun T := ⟨(AdSStress.stressEquiv hL).symm T.val,periodic_inverse hL T⟩
  left_inv s := Subtype.ext ((AdSStress.stressEquiv hL).symm_apply_apply s.val)
  right_inv T := Subtype.ext ((AdSStress.stressEquiv hL).apply_symm_apply T.val)

theorem from_stress (hL : L ≠ 0) (s : Global L) (p : Cylinder) :
    metricTensor s p =
      let T := stressTensor s (p.1,p.2.1)
      bulk (exp p.2.2) (T 0 0) (T 0 1) L := by
  simp only [metricTensor,radial hL,stressTensor]
  rfl

theorem stress_injective (hL : L ≠ 0) : Function.Injective (stressTensor (L := L)) := by
  intro s v h
  apply (correspondenceOnCylinder hL).injective
  apply Subtype.ext
  have e (t : ℝ) : coefficients s (Circle.exp 0,t,0) = coefficients v (Circle.exp 0,t,0) := by
    have r := congrFun h (Circle.exp 0,t)
    exact Prod.ext (congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 0) r)
      (congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 1) r)
  have f (t : ℝ) := waves hL s t 0 0
  simp only [e,add_zero,sub_zero] at f
  have g (t : ℝ) := waves hL v t 0 0
  simp only [add_zero,sub_zero] at g
  exact Prod.ext (Subtype.ext (funext fun t => (f t).1.symm.trans (g t).1))
    (Subtype.ext (funext fun t => (f t).2.symm.trans (g t).2))

/-- Every periodic smooth Ward tensor determines one global solution.
Its pullback has precisely that stress as the asymptotic coefficient. -/
theorem global_reconstruction (hL : L ≠ 0) (T : Stresses) :
    ∃! s : Global L, AdSStress.HasStress L (liftedMetric s) T.val.val := by
  have e (s : Global L) : AdSStress.HasStress L (liftedMetric s) T.val.val ↔
      stressCorrespondence hL s = T := by
    rw [liftedMetric, AdSStress.has_stress_iff hL s.val,← Subtype.val_inj,← Subtype.val_inj]
    rfl
  simp_rw [e]
  let e := stressCorrespondence hL
  exact ⟨e.symm T,e.apply_symm_apply T, fun s h =>
    e.injective (h.trans (e.apply_symm_apply T).symm)⟩

def boundaryPair (L : ℝ) (g : Cylinder → Mat ℝ) (z : Boundary) (q : ℝ) : ℝ × ℝ :=
  let m := g (z.1,z.2,q)
  ((m 0 0/L^2+(exp q)^2)/4,m 0 2/L^2/2)

theorem read_metric (hL : L ≠ 0) (s : Global L) (z : Boundary) (q : ℝ) :
    boundaryPair L (metricTensor s) z q = atBoundary s z := by
  obtain ⟨x,t⟩ := z
  simp [boundaryPair,from_stress hL,stressTensor,AdSGravity.bulk,AdSGravity.metric,
    BTZ.metric]
  apply Prod.ext <;> dsimp <;> field_simp
  ring

theorem read_limit (hL : L ≠ 0) (s : Global L) (z : Boundary) :
    Filter.Tendsto (boundaryPair L (metricTensor s) z) Filter.atTop (𝓝 (atBoundary s z)) := by
  rw [show boundaryPair L (metricTensor s) z = fun _ => atBoundary s z from
    funext (read_metric hL s z)]
  exact tendsto_const_nhds

theorem metric_injective (hL : L ≠ 0) : Function.Injective (metricTensor (L := L)) := by
  intro s v h
  apply stress_injective hL
  funext z
  have e := read_metric hL s z 0
  rw [h,read_metric hL v] at e
  rw [stressTensor,stressTensor,e]

end
end Theory.AdSCylinder
