import math.WeylVacua
import math.UnitaryContinuity

/-!
# A continuous unitary lift of symplectic transformations

Transport a Gaussian vector by projecting and normalizing. The overlap
is always nonzero, giving a continuous choice without patching local
phases. Weyl translates of that vector span a dense subspace.
-/

namespace Theory.Weyl.System
noncomputable section
open MeasureTheory Filter CyclicIsometry
open scoped InnerProductSpace

variable {V H X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : Frame V}
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace H]
  [TopologicalSpace X] [FirstCountableTopology X]
  (S : System F H) (M : X → V ≃ₗ[ℝ] V)

omit [CompleteSpace H] in
theorem continuous_projection (hr : S.Regular) (h : ∀ t, Symplectic F (M t))
    (hc : ∀ z, Continuous (fun t => M t z)) (u : H) :
    Continuous (fun t => (S.relabel (h t)).projection u) := by
  let A := fun t z => gaussian z • S.W (M t z) u
  refine continuous_of_dominated (F := A) (fun t =>
    ((S.relabel (h t)).integrable_orbit (S.relabel_regular hr (h t)) u).aestronglyMeasurable)
    ?_ (gaussian_integrable.norm.mul_const ‖u‖) ?_
  · exact fun _ => Eventually.of_forall fun _ => by simp [A,norm_smul]
  · exact Eventually.of_forall fun z => continuous_const.smul ((hr u).comp (hc z))

theorem lift [Nontrivial H] (hr : S.Regular) (hi : S.Irreducible)
    (h : ∀ t, Symplectic F (M t)) (hc : ∀ z, Continuous (fun t => M t z)) :
    ∃ U : X → H ≃ₗᵢ[ℂ] H, Strong U ∧ ∀ t, S.Implements (M t) (U t) := by
  obtain ⟨u,hu,hg⟩ := S.cyclic_gaussian hr hi
  let T := fun t => S.relabel (h t)
  let w := fun t => (T t).projection u
  let v := fun t => normalized (w t)
  have hn (t) : w t ≠ 0 := S.projection_ne hr (h t) hg
  have cw : Continuous w := S.continuous_projection M hr h hc u
  have cv : Continuous v := by
    have a : Continuous (fun t => (‖w t‖⁻¹ : ℂ)) :=
      (Complex.continuous_ofReal.comp cw.norm).inv₀ (fun t => by simp [hn t])
    exact a.smul cw
  have step (t) : ∃ U : H ≃ₗᵢ[ℂ] H, U u = v t ∧ S.Implements (M t) U := by
    have r := S.relabel_regular hr (h t)
    have n : ‖v t‖ = 1 := normalized_unit (hn t)
    have he : (T t).projection (v t) = v t := (T t).normalized_fixed r u
    have g := (T t).vacuum_character r he n
    have total := (T t).cyclic (S.relabel_irreducible hi (h t))
      (show v t ≠ 0 from fun e => by simp [e] at n)
    exact S.intertwine (T t) hu total hg g
  choose U hv hu' using step
  refine ⟨U,strong_of_total hu ?_,hu'⟩
  intro z
  simp_rw [fun t => hu' t z u,hv]
  have c : Strong (fun t => S.W (M t z)) := fun w => (hr w).comp (hc z)
  exact c.apply cv

end
end Theory.Weyl.System
