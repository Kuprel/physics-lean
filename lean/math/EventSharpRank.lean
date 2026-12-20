import math.EventAdS
import math.EventQuantumWave

/-!
# Sharpness of the rank bound and an AdS example in every dimension

A factored flat signed separation requires at most d+2 columns. For
the flat protocol this matches the lower bound at every event. Thus
the null-cone result and the AdS extension have explicit Born examples.
-/

namespace Theory.EventGeometry
noncomputable section
open Set Module

variable {E : Type*} {D : Table E} {n : ℕ}

theorem finite_scaled {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (G : LinearMap.BilinForm ℝ V) (symm : G.IsSymm) (f : E → V) (s : E → ℝ)
    (rep : ∀ x y, D x y = s x * s y * G (f x - f y) (f x - f y)) :
    FiniteRank D ∧ rank D ≤ finrank ℝ V + 2 := by
  let L : (ℝ × ℝ × V) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun z x => s x * (z.1 + z.2.1 * G (f x) (f x) + G (f x) z.2.2)
      map_add' := by intros; funext x; simp; ring
      map_smul' := by intros; funext x; simp; ring }
  have incl : profiles D ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    refine ⟨(s y * G (f y) (f y),s y,(-2*s y) • f y),?_⟩
    funext x
    simp only [L,LinearMap.coe_mk,AddHom.coe_mk,column,rep,map_sub,LinearMap.sub_apply,
      map_smul,smul_eq_mul,symm.eq (f y) (f x)]
    ring
  have _ : FiniteDimensional ℝ (LinearMap.range L) := L.finiteDimensional_range
  refine ⟨FiniteDimensional.of_injective _ (Submodule.inclusion_injective incl),
    (Submodule.finrank_mono incl).trans (L.finrank_range_le.trans ?_)⟩
  rw [finrank_prod,finrank_prod,finrank_self]
  omega

namespace Wave

theorem flat_form (n : ℕ) (v : Point n) :
    form 0 v = minkowski n ((nullFrame n 0).symm v) ((nullFrame n 0).symm v) := by
  rw [← diagonal 0,LinearEquiv.apply_symm_apply]

theorem flat_rank (e : E ≃ Point n) (p : E) :
    let D := contrast (sample (fun _ => 0) e)
    FiniteRank D ∧ rank D = n+4 ∧ rank D = dimension D p + 2 := by
  intro D
  have a : Profile (fun _ : Point n => 0) := ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨k,_,g⟩ := sample_geometry a e p
  have up := finite_scaled (D := D) (minkowski n) (minkowski_symm n)
    (fun x => (nullFrame n 0).symm (e x)) (fun _ => 1) (by
      intro x y
      rw [show D x y = _ from sample_interval (fun _ => 0) e x y,interval,
        zero_add,zero_div,one_mul,one_mul,flat_form,map_sub])
  have down := Cone.rank_bound (D := D) (p := p) (balanced _) up.1 g (by rw [k]; omega)
  have f : finrank ℝ (Point n) = n+2 := by
    simp only [Point,finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    omega
  have bound := up.2
  rw [f] at bound
  change dimension D p = n+2 at k
  exact ⟨up.1,by omega,by omega⟩

theorem flat_AdS (e : E ≃ Point n) (p : E) :
    let P := sample (fun _ => 0) e
    Valid P ∧ Born P ∧ dimension (contrast P) p = n+2 ∧ rank (contrast P) = n+4 ∧
      Nonempty (Holography.Minimal (contrast P) p (n+1)) := by
  intro P
  have a : Profile (fun _ : Point n => 0) := ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨k,l,_⟩ := sample_geometry a e p
  obtain ⟨f,h,t⟩ := flat_rank e p
  exact ⟨valid _ _,born _ _,k,h,Holography.minimal (balanced _) f l t⟩

end Wave
end
end Theory.EventGeometry
