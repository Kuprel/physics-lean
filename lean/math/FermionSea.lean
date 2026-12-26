import math.FermionOverlap

/-!
# The vacuum and the occupied subspaces of two Slater states

Work in the covariance formulation of the free complex chiral fermion.
A pure gauge-invariant quasi-free state is specified by its occupied
orthogonal projection. The two changes have rank one, in opposite
spectral subspaces of the same Hamiltonian.
-/
namespace Theory.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

abbrev Op := H →ₗ[ℂ] H

structure Slater (P : Op) : Prop where
  symm : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ
  idem : ∀ x, P (P x) = P x

def filled (v : H) : H :=
  ((Lp.memLp v).indicator (measurableSet_Iic (a := (0:ℝ))).nullMeasurableSet).toLp _

theorem filled_ae (v : H) : ⇑(filled v) =ᵐ[volume] (Iic (0:ℝ)).indicator v :=
  MemLp.coeFn_toLp _

def sea : Op where
  toFun := filled
  map_add' v w := by
    apply Lp.ext
    filter_upwards [filled_ae (v+w),Lp.coeFn_add v w,Lp.coeFn_add (filled v) (filled w),
      filled_ae v,filled_ae w] with ξ a b c d e
    rw [a,c,Pi.add_apply,d,e]
    by_cases h : ξ ≤ 0 <;> simp only [indicator,mem_Iic,h,ite_true,ite_false,b,Pi.add_apply,add_zero]
  map_smul' z v := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [filled_ae (z • v),Lp.coeFn_smul z v,Lp.coeFn_smul z (filled v),
      filled_ae v] with ξ a b c d
    by_cases h : ξ ≤ 0 <;> simp [a,c,indicator,h,b,d]

theorem sea_ae (v : H) : ⇑(sea v) =ᵐ[volume] (Iic (0:ℝ)).indicator v := filled_ae v

theorem vacuum : Slater sea where
  symm v w := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sea_ae v,sea_ae w] with ξ a b
    by_cases h : ξ ≤ 0 <;> simp [a,b,indicator,h]
  idem v := by
    apply Lp.ext
    filter_upwards [sea_ae (sea v),sea_ae v] with ξ a b
    by_cases h : ξ ≤ 0 <;> simp [a,b,indicator,h]

theorem empty_particle (g : Test) : sea (particle g) = 0 := by
  apply Lp.ext
  filter_upwards [sea_ae (particle g),particle_ae g] with ξ a b
  by_cases h : ξ ≤ 0
  · simp [a,b,upper,indicator,h,not_lt.mpr h]
  · simp [a,indicator,h]

theorem filled_hole (g : Test) : sea (hole g) = hole g := by
  apply Lp.ext
  filter_upwards [sea_ae (hole g),hole_ae g] with ξ a b
  by_cases h : ξ ≤ 0 <;> simp [a,b,lower,indicator,h]

def ray (u : H) : Op :=
  ((‖u‖ : ℂ)^2)⁻¹ • (InnerProductSpace.rankOne ℂ u u).toLinearMap

theorem ray_apply (u v : H) : ray u v = (⟪u,v⟫_ℂ / (‖u‖:ℂ)^2) • u := by
  simp [ray,InnerProductSpace.rankOne_apply,smul_smul,div_eq_inv_mul]

theorem ray_state {u : H} (hu : u ≠ 0) : Slater (ray u) where
  symm v w := by
    rw [ray_apply,ray_apply,inner_smul_left,inner_smul_right,map_div₀,inner_conj_symm,
      map_pow,Complex.conj_ofReal]
    ring
  idem v := by
    have he : ray u u = u := by
      rw [ray_apply,inner_self_eq_norm_sq_to_K]
      have hz : (‖u‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
      change (((‖u‖:ℂ)^2) / (‖u‖:ℂ)^2) • u = u
      rw [div_self (pow_ne_zero 2 hz),one_smul]
    rw [ray_apply u v,map_smul,he]


def occupied (D : Setup) : Bool → Op
  | true => sea + ray (particle D.g)
  | false => sea - ray (hole D.g)

theorem states (D : Setup) (b : Bool) : Slater (occupied D b) := by
  cases b
  · have h := ray_state D.nonzero.2.1
    have h₁ (v) : sea (ray (hole D.g) v) = ray (hole D.g) v := by
      rw [ray_apply,map_smul,filled_hole]
    have h₂ (v) : ray (hole D.g) (sea v) = ray (hole D.g) v := by
      rw [ray_apply,ray_apply,← vacuum.symm,filled_hole]
    constructor
    · intro v w
      simp only [occupied,LinearMap.sub_apply,inner_sub_left,inner_sub_right,vacuum.symm,h.symm]
    · intro v
      simp only [occupied,LinearMap.sub_apply,map_sub,vacuum.idem,h.idem,h₁,h₂,sub_self,sub_zero]
  · have h := ray_state D.nonzero.1
    have h₁ (v) : sea (ray (particle D.g) v) = 0 := by
      rw [ray_apply,map_smul,empty_particle,smul_zero]
    have h₂ (v) : ray (particle D.g) (sea v) = 0 := by
      rw [ray_apply,← vacuum.symm,empty_particle,inner_zero_left,zero_div,zero_smul]
    constructor
    · intro v w
      simp only [occupied,LinearMap.add_apply,inner_add_left,inner_add_right,vacuum.symm,h.symm]
    · intro v
      simp only [occupied,LinearMap.add_apply,map_add,vacuum.idem,h.idem,h₁,h₂,add_zero,zero_add]

end
end Theory.NullFermion
