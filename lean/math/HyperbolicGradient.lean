import math.HyperbolicRefinement

/-!
# From bounds on partial derivatives to uniform local Lipschitz bounds
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

abbrev Dual := Event →L[ℝ] ℝ

def timeForm : Dual := ContinuousLinearMap.fst ℝ ℝ Space
def spaceForm (i : Index) : Dual :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Space)

def assemble (s : ℝ) (v : Index → ℝ) : Dual :=
  s • timeForm + ∑ i, v i • spaceForm i

theorem assemble_apply (s v p) :
    assemble s v p = s*p.1 + ∑ i, v i * p.2 i := by
  simp only [assemble,add_apply,smul_apply,sum_apply,smul_eq_mul]
  rfl

theorem expand (p : Event) : p.1 • T + ∑ i, p.2 i • axis i = p := by
  ext j
  · simp [T,axis,Fin.sum_univ_three]
  · fin_cases j <;> simp [T,axis,Fin.sum_univ_three]

theorem components (L : Dual) :
    assemble (L T) (fun i => L (axis i)) = L := by
  apply ContinuousLinearMap.ext
  intro p
  rw [assemble_apply]
  conv_rhs => rw [← expand p,map_add,map_smul,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

@[simp] theorem assemble_time (s v) : assemble s v T = s := by
  simp [assemble_apply,T]

@[simp] theorem assemble_space (s v i) : assemble s v (axis i) = v i := by
  simp [assemble_apply,axis,Pi.single_apply]

theorem norm_gradient {g : Scalar} {p : Event} {B D : ℝ}
    (ht : |dir T g p| ≤ B) (hx : ∀ i, |dir (axis i) g p| ≤ D) :
    ‖fderiv ℝ g p‖ ≤ B*‖timeForm‖ + ∑ i, D * ‖spaceForm i‖ := by
  rw [← components (fderiv ℝ g p)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le ..).trans ?_))
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)

variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι}
  {f : Vector ι} {a : ℝ}

theorem time_in_ball {p q : Event} (hq : q ∈ Metric.ball p 1) (a : ℝ) :
    |q.1-a| ≤ |p.1-a|+1 := by
  have l : |q.1-p.1| ≤ dist q p := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  linarith [abs_sub_le q.1 p.1 a,Metric.mem_ball.mp hq]

theorem Refinement.lipschitz (V : Refinement K a A f) (ha : A.In K)
    (hf : ∀ i, Localized K (f i)) (hk : IsCompact K) (w : Word) (i : ι) (p : Event) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∀ q ∈ Metric.ball p 1,
      ‖jet w (V.u m i) q - jet w (V.u m i) p‖ ≤ C * ‖q-p‖ := by
  let R := |p.1-a|+1
  obtain ⟨B,_,b⟩ := V.time_bound ha hf hk w i R
  obtain ⟨D,_,d⟩ := V.jets ha hf hk (w.length+1) R
  refine ⟨B*‖timeForm‖ + ∑ k, D * ‖spaceForm k‖,?_⟩
  filter_upwards [b,d] with m bm dm q hq
  refine (convex_ball p 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (smooth_jet ((V.trial m).loc i).smooth w).differentiable (by simp) x)
    (fun x hx => norm_gradient (bm x (time_in_ball hx a)) ?_)
    (Metric.mem_ball_self zero_lt_one) hq
  intro j
  exact dm _ (time_in_ball hx a) i (j::w) le_rfl x.2

end
end Theory.Hyperbolic
