import math.AnalyticOrbit

/-!
# Local isometries and the deficiency pairing

Multiply the symmetric operator by c = ±i before forming the orbit.
The power series then preserves norm on its interval of convergence.
Every deficiency pairing grows by the factor exp(t).
-/
namespace Theory.AnalyticOrbit
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex Submodule GraphDeficiency
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Submodule ℂ (H × H)} {v w : ℕ → H} {c : ℂ} {r t : ℝ} {z : H}

def Orbit (G : Submodule ℂ (H × H)) (c : ℂ) (w : ℕ → H) :=
  ∀ n, (w n, -c • w (n+1)) ∈ G

theorem Orbit.next (h : Orbit G c w) : Orbit G c (shift w) := fun n => h (n+1)

theorem Orbit.add (h : Orbit G c w) (k : Orbit G c v) : Orbit G c (w+v) := by
  intro n
  rw [Pi.add_apply,Pi.add_apply,smul_add]
  exact G.add_mem (h n) (k n)

theorem Orbit.smul (h : Orbit G c w) (a : ℝ) : Orbit G c (a • w) := by
  intro n
  rw [Pi.smul_apply,Pi.smul_apply,smul_comm]
  exact G.smul_of_tower_mem a (h n)

theorem closed_symmetry (s : G ≤ G.adjoint) {x y : H} (h : (x,y) ∈ G.topologicalClosure) :
    ⟪y,x⟫_ℂ = ⟪x,y⟫_ℂ := by
  have k := adjoint_closure s h
  have d : IsClosed {p : H × H | ⟪p.2,x⟫_ℂ = ⟪p.1,y⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  exact closure_minimal (fun _ e => sub_eq_zero.mp ((mem_adjoint_iff _ _).mp k _ _ e)) d h

variable [CompleteSpace H]

theorem Orbit.series (h : Orbit G c w) (b : Regular r w) (a : t ∈ Ioo (-r) r) :
    (path w t,-c • path (shift w) t) ∈ G.topologicalClosure := by
  have e := (b.series a).prodMk ((b.next.series a).const_smul (-c))
  apply G.isClosed_topologicalClosure.mem_of_tendsto e
  refine Eventually.of_forall fun f => G.le_topologicalClosure (G.sum_mem ?_)
  intro n _
  change (coeff t n • w n, -c • coeff t n • w (n+1)) ∈ G
  rw [smul_comm]
  exact G.smul_of_tower_mem (coeff t n) (h n)

theorem Orbit.isometry (h : Orbit G c w) (s : G ≤ G.adjoint) (e : c = I ∨ c = -I)
    (b : Regular r w) (a : t ∈ Ioo (-r) r) : ‖path w t‖ = ‖w 0‖ := by
  have q : starRingEnd ℂ (-c) = c := by rcases e with rfl|rfl <;> simp
  have k : c ≠ 0 := by rcases e with rfl|rfl <;> simp
  have d (x : ℝ) (j : x ∈ Ioo (-r) r) :
      HasDerivAt (fun y => ⟪path w y,path w y⟫_ℂ) 0 x := by
    have u := closed_symmetry s (h.series b j)
    rw [inner_smul_left,inner_smul_right,q,neg_mul] at u
    apply ((b.rate j).inner ℂ (b.rate j)).congr_deriv
    apply mul_left_cancel₀ k
    rw [mul_add,u,add_neg_cancel,mul_zero]
  have p := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
    (fun x j => (d x j).differentiableAt.differentiableWithinAt)
    (fun x j => (d x j).deriv) a (show 0 ∈ Ioo (-r) r by
      constructor <;> linarith only [a.1,a.2])
  rw [at_zero,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at p
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast p)

theorem Orbit.overlap (h : Orbit G c w) (e : c = I ∨ c = -I)
    (j : (z,c • z) ∈ G.adjoint) (b : Regular r w) (a : t ∈ Ioo (-r) r) :
    ‖⟪z,path w t⟫_ℂ‖ = Real.exp t * ‖⟪z,w 0⟫_ℂ‖ := by
  have g (n : ℕ) : ⟪z,w n⟫_ℂ = ⟪z,w 0⟫_ℂ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have d := sub_eq_zero.mp ((mem_adjoint_iff _ _).mp j _ _ (h n))
      have q : starRingEnd ℂ (-c) = c := by rcases e with rfl|rfl <;> simp
      have k : c ≠ 0 := by rcases e with rfl|rfl <;> simp
      change ⟪-c • w (n+1),z⟫_ℂ = ⟪w n,c • z⟫_ℂ at d
      rw [inner_smul_left,inner_smul_right,q] at d
      rw [← ih,← inner_conj_symm,← inner_conj_symm z,mul_left_cancel₀ k d]
  let f := (innerSL ℂ z).restrictScalars ℝ
  have p : HasSum (coeff t) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have u : f (path w t) = Real.exp t • ⟪z,w 0⟫_ℂ := by
    apply (f.hasSum (b.series a)).unique
    apply (p.smul_const _).congr_fun
    intro n
    rw [map_smul,show f (w n) = _ from g n]
  change ‖f (path w t)‖ = _
  rw [u,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

end
end Theory.AnalyticOrbit
