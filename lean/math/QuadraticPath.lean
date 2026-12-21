import math.QuadraticContinuity
import math.GalerkinUnitary

/-!
# A time-dependent Hermitian combination of moving bilocals

We use the algebraic word span as the common invariant test domain.
The test generator is i times the field because tests occur in the
second slot of ⟪ψ,y⟫. The state consequently evolves with −i.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators Galerkin
open scoped InnerProductSpace

variable {H I K Λ : Type} {k : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {x : I → H} {f : Prep I → K}

theorem induction {P : core f → Prop} (a : ∀ p, P (input f p)) (b : P 0)
    (d : ∀ y z, P y → P z → P (y+z)) (e : ∀ c : ℂ, ∀ y, P y → P (c • y))
    (v : core f) : P v := by
  obtain ⟨v,h⟩ := v
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact a i
  | zero => exact b
  | add y z u w p q => exact d ⟨y,u⟩ ⟨z,w⟩ p q
  | smul c y u p => exact e c ⟨y,u⟩ p

variable [Fintype Λ] (m : Model t x f)

structure Path (x : I → H) (Λ : Type) [Fintype Λ] where
  legs : ℝ → Λ → Fin 2 → I
  amplitude : ℝ → Λ → ℂ
  continuous_legs : ∀ j i, Continuous (fun s => x (legs s j i))
  continuous_amplitude : ∀ j, Continuous (fun s => amplitude s j)
  bounded : ∃ C, ∀ s, size (legs s) (amplitude s) x ≤ C

variable (J : Path x Λ)

def Model.test (s : ℝ) : Module.End ℂ (core f) :=
  Complex.I • (symmetric (J.legs s) (J.amplitude s) m.total m.realizes).action

theorem Model.on_word (s : ℝ) (p : Prep I) :
    (m.test J s (input f p)).val =
      Complex.I • insertions (J.legs s) (J.amplitude s) t x f p := by
  rw [Model.test,LinearMap.smul_apply,Submodule.coe_smul_of_tower,SymmetricCore.marked]

theorem Model.skew (s : ℝ) (v w : core f) :
    ⟪m.test J s v,w⟫_ℂ + ⟪v,m.test J s w⟫_ℂ = 0 := by
  let q := symmetric (J.legs s) (J.amplitude s) m.total m.realizes
  have h : ⟪q.action v,w⟫_ℂ = ⟪v,q.action w⟫_ℂ :=
    WordOperators.extend q.pairing (q.acts v) (q.acts w)
  change ⟪Complex.I • q.action v,w⟫_ℂ + ⟪v,Complex.I • q.action w⟫_ℂ = 0
  rw [inner_smul_left,inner_smul_right,Complex.conj_I,h,neg_mul,neg_add_cancel]

theorem Model.continuous_test (v : core f) : Continuous (fun s => (m.test J s v).val) := by
  refine induction (P := fun y => Continuous (fun s => (m.test J s y).val)) ?_ ?_ ?_ ?_ v
  · intro p
    simp_rw [m.on_word]
    exact continuous_const.smul (continuous_insertions m J.continuous_legs
      J.continuous_amplitude p)
  · simp only [map_zero,Submodule.coe_zero]
    exact continuous_const
  · intro y z p q
    simp only [map_add,Submodule.coe_add]
    exact p.add q
  intro c y p
  simp only [map_smul,Submodule.coe_smul_of_tower]
  exact continuous_const.smul p

theorem Model.law : Law (m.test J) := ⟨m.skew J,m.continuous_test J⟩

end
end Theory.QuadraticWords
