import math.QuadraticPropagator
import math.GalerkinConvergence

/-!
# Transport of nonautonomous source experiments

It suffices to test the differential equation on individual preparations.
Every identification of preparations transports the entire evolution, even
from initial states outside the common operator core.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators Galerkin Filter
open scoped InnerProductSpace

variable {H I K E Λ : Type} [Fintype Λ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {t : ℂ} {x : I → H} {f : Prep I → K} {g : Prep I → E}
  (m : Model t x f) (n : Model t x g) (J : Path x Λ)

theorem Model.weak_iff {ψ : ℝ → K} :
    Weak (m.test J) ψ ↔ ∀ p : Prep I, ∀ r : ℝ,
      HasDerivAt (fun b => ⟪ψ b,f p⟫_ℂ)
        (Complex.I * ⟪ψ r,insertions (J.legs r) (J.amplitude r) t x f p⟫_ℂ) r := by
  constructor
  · intro h p r
    have a := h (input f p) r
    rw [m.on_word,inner_smul_right] at a
    exact a
  intro h y
  refine induction (P := Tests (m.test J) ψ) ?_ ?_ ?_ ?_ y
  · intro p r
    rw [m.on_word,inner_smul_right]
    exact h p r
  · intro r
    simp only [Submodule.coe_zero,map_zero,inner_zero_right]
    exact hasDerivAt_const _ _
  · intro y z a b r
    simpa only [Pi.add_def,Submodule.coe_add,map_add,inner_add_right] using (a r).add (b r)
  intro c y a r
  simpa only [Submodule.coe_smul_of_tower,map_smul,inner_smul_right] using (a r).const_mul c

variable [CompleteSpace K] [CompleteSpace E]

theorem Model.transport {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p)
    (s r : ℝ) (y : K) :
    T (m.propagator J s r y) = n.propagator J s r (T y) := by
  let ψ := fun b => T (m.propagator J s b y)
  have h : Weak (n.test J) ψ := by
    apply (n.weak_iff J).mpr
    intro p u
    have w : T (insertions (J.legs u) (J.amplitude u) t x f p) =
        insertions (J.legs u) (J.amplitude u) t x g p :=
      map _ _ T.toLinearEquiv.toLinearMap e _ _ _
    simp only [ψ,← w,← e,T.inner_map_map]
    exact m.trace J s y p u
  have b : Bounded ψ := by
    refine ⟨‖y‖,norm_nonneg _,fun u => ?_⟩
    simp only [ψ,LinearIsometryEquiv.norm_map,le_refl]
  have a : ψ s = T y := congrArg T ((m.system J).initial s y)
  exact congrFun ((n.system J).identify s h b a) r

theorem Model.approximation {A : Type} {l : Filter A} {v : A → ℝ → K} {s : ℝ} {y : K}
    (h : Retains (m.test J) s y l v) {S : Set ℝ} (c : IsCompact S) :
    TendstoUniformlyOn v (fun r => m.propagator J s r y) l S :=
  (m.system J).compact h c

end
end Theory.QuadraticWords
