import math.QuadraticPropagator
import math.GalerkinWindows

/-!
# Uniform bounds across finite source families

Each factor can use a different number of terms, a different list
of modes, a different coefficient vector and a different time.
The estimate depends only on a common bound on total source size.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators WordWeights Galerkin Filter Topology
open scoped InnerProductSpace

variable {H I K Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {x : I → H} {f : Prep I → K} (m : Model t x f)
  {Λ : Z → Type} [∀ i, Fintype (Λ i)] (J : ∀ i, Path x (Λ i)) {C : ℝ} (c : 0 ≤ C)
  (d : ∀ i s, size ((J i).legs s) ((J i).amplitude s) x ≤ C)

include c d

theorem Model.product_bound (q : List (Z × ℝ)) :
    Bound x (input f) (Galerkin.product (fun i => m.test (J i)) q)
      q.length (C ^ q.length) := by
  induction q with
  | nil =>
    intro k p
    rw [Galerkin.product,Module.End.one_apply,List.length_nil,pow_zero,mul_one]
    exact base m.realizes m.contraction p
  | cons z q ih =>
    intro k p
    obtain ⟨i,s⟩ := z
    rw [Galerkin.product,Module.End.mul_apply,Model.test,LinearMap.smul_apply,
      lifted _ _ m.total m.realizes,map_smul,norm_smul,Complex.norm_I,one_mul,
      List.length_cons,pow_succ]
    refine (one_step ((J i).legs s) ((J i).amplitude s) ih (pow_nonneg c _)
      m.contraction p).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d i s) (pow_nonneg c _))
        (positive _).le) (nonneg _ _)

theorem Model.mixture : Mixed (fun i => m.test (J i)) := by
  refine ⟨radius C,radius_pos c,Set.range (input f),?_,?_⟩
  · intro z h
    apply m.total
    intro i
    have w : ⟪z,f i⟫_ℂ = 0 := h (input f i) ⟨i,rfl⟩
    rw [← inner_conj_symm,w,map_zero]
  rintro _ ⟨⟨k,p⟩,rfl⟩
  refine ⟨fun n => scale (k+n) * C^n * weight x p,fun q => m.product_bound J c d q p,?_⟩
  have r := radius_pos c
  have z := (summable_geometric_of_lt_one (by positivity) (control c)).mul_right
    (growth k * weight x p)
  apply Summable.tendsto_atTop_zero
  refine Summable.of_nonneg_of_le ?_ ?_ z
  · intro n
    have v := nonneg x p
    unfold AnalyticOrbit.coeff scale
    positivity
  intro n
  simpa only [Nat.add_zero,pow_zero,mul_one] using majorant c (nonneg x p) k n 0

end
end Theory.QuadraticWords
