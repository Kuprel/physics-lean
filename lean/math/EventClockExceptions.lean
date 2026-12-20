import math.EventClockSolver
import math.EventClockAnalytic

/-!
# Only finitely many exceptional times on a bounded window

The determinant for an exact 42-entry recovery is analytic. It is
nonzero close to preparation except at zero. The identity theorem
rules out an accumulation point of failed tests at any finite time.
-/
namespace Theory.EventGeometry.Orbital.Solver
noncomputable section
open Matrix Set Filter Topology JacobiEvolution JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator

theorem analytic_det {M : ℝ → Mat} {t : ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun s => M s i j) t) :
    AnalyticAt ℝ (fun s => (M s).det) t := by
  simp only [Matrix.det_fin_three]
  repeat' first | exact h _ _ | apply AnalyticAt.fun_mul | apply AnalyticAt.fun_sub |
    apply AnalyticAt.fun_add

theorem analytic_test {M : ℝ → Mat} {t : ℝ} (h : AnalyticAt ℝ M t) :
    AnalyticAt ℝ (fun s => determinant (M s)) t := by
  have e (i j : Fin 3) : AnalyticAt ℝ (fun s => M s i j) t :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.analyticAt _).comp h
  have d (i : Entries) (j : Fin 3) : AnalyticAt ℝ (fun s => design (M s) i j) t := by
    simp only [design,LinearMap.toMatrix'_apply,action,LinearMap.coe_mk,AddHom.coe_mk,pack,
      Matrix.sub_apply,Matrix.mul_apply]
    apply AnalyticAt.fun_sub
    · apply Finset.analyticAt_fun_sum
      exact fun k _ => (e _ _).fun_mul analyticAt_const
    · apply Finset.analyticAt_fun_sum
      exact fun k _ => analyticAt_const.fun_mul (e _ _)
  unfold determinant
  apply (analytic_det e).fun_mul
  apply analytic_det
  intro i j
  simp only [gram,Matrix.mul_apply,transpose_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (d k i).fun_mul (d k j)

theorem failures_finite (C : Circle) (Q : Mat) (o : Q*Qᵀ = 1) {I : Set ℝ} (c : IsCompact I) :
    {t ∈ I | ¬ Full.Good (Full.sample (C.experiment Q) t)}.Finite := by
  let F := C.experiment Q
  let f := fun s => determinant (B F s)
  have h : AnalyticOnNhd ℝ f univ :=
    fun t _ => analytic_test ((C.rotating Q o).analytic t (mem_univ _))
  have e (t : ℝ) : Full.Good (Full.sample F t) ↔ f t ≠ 0 := by
    simp only [test,Full.sample_eq,B_encode,f]
  by_contra bad
  obtain ⟨x,_,a⟩ := Set.Infinite.exists_accPt_of_subset_isCompact bad c (fun _ p => p.1)
  have w : ∃ᶠ t in 𝓝[≠] x, f t = 0 :=
    (frequently_mem_iff_neBot.mpr a).mono fun t k => not_ne_iff.mp (mt (e t).mpr k.2)
  have z := h.eq_of_frequently_eq (analyticOnNhd_const (v := (0:ℝ))) w
  obtain ⟨u,l⟩ := (usable C Q o).exists
  exact (e u).mp l.1 (congrFun z u)

theorem recovery_window (C : Circle) (Q : Mat) (o : Q*Qᵀ = 1) (a b : ℝ) :
    ∃ S : Finset ℝ, ∀ t ∈ Icc a b, t ∉ S →
      let p := Full.sample (C.experiment Q) t
      Full.Good p ∧ Full.clock p = t ∧ orbitAngle p = C.radius C.rider := by
  classical
  let h := failures_finite C Q o (isCompact_Icc (a := a) (b := b))
  refine ⟨h.toFinset,fun t ht nt => ?_⟩
  have g : Full.Good (Full.sample (C.experiment Q) t) := by
    by_contra k
    exact nt (h.mem_toFinset.mpr ⟨ht,k⟩)
  have d : Observed (Full.sample (C.experiment Q) t) C t := ⟨Q,o,rfl⟩
  exact ⟨g,(d.recover g).1,(d.clock_and_light g).2.2.2.2.2.2.2⟩

end
end Theory.EventGeometry.Orbital.Solver
