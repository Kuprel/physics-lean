import math.FieldLocality
import math.PulseStatistics

/-!
# Using field locality in the spin-statistics arguments

The causal law supplies one speed. Matching supports of a particular
field model to laboratory regions at that speed is a geometric input.
The pulses and mode calibrations remain properties of the field model.
-/
namespace Theory.PulseCausality
noncomputable section
open FieldLocality ModelOperations LabInterference ObserverSpectrum
  TensorProduct LocalPairs PremiseLinks SpinStatistics

variable {Frame Link ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (S : Experiment Frame (F × F) Link) (φ : InteractingStatistics.Field ι F H n)
    (K : PulseStatistics.Controls φ)

/-- The support of a paired pulse is the union of its two supports. -/
def paired : FieldLocality.Controls (F × F) (H ⊗[ℂ] H) where
  gates p := K.ops p.1 p.2
  iso p := K.unitary p.1 p.2

def Separated (c : ℝ) (sep : F → F → Prop) : Prop :=
  ∀ f a g b, sep f g → sep a b → sep f b → sep a g → Outside S c (f,a) (g,b)

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Port O)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℂ F]
    (M : Multiplet ι F H E n)

section Modes
open Matrix

variable {Site G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (R : Experiment Frame Site Link) (L : FieldLocality.Controls Site G) (Ω : H)

/-- Calibration for a free contraction. The first local insertion moves
the tag from 0 to 1. The second acts on either sector with relative
factor -ζ. This records how the exchange convention is implemented. It
specifies the action of each insertion separately, with no product law.
Local access to these tagged operators is a property of the mode model. -/
def Tagged (p q : Site) (ζ : ℝ) (value : ℂ) : Prop :=
  ∃ (a b : Module.End ℂ H) (J₀ J₁ : H →ₗ[ℂ] G) (X Y Z : Module.End ℂ G),
    Function.Injective J₁ ∧ Observables L p X ∧ Observables L q Y ∧
    (∀ u v, inner ℂ u (Y v) = inner ℂ (Z u) v) ∧
    (∀ v, X (J₀ v) = J₁ (a v)) ∧ (∀ v, Y (J₀ v) = J₀ (b v)) ∧
    (∀ v, Y (J₁ v) = -(ζ : ℂ) • J₁ (b v)) ∧
    value = inner ℂ Ω (a (b Ω) + (ζ : ℂ) • b (a Ω))

/-- Ordinary locality for tagged observables gives the graded vacuum
bracket. In particular this does not commute two bare odd fields. -/
theorem contraction {p q : Site} {ζ : ℝ} {value : ℂ}
    (loc : Local R L p q) (tag : Tagged L Ω p q ζ value) : value = 0 := by
  obtain ⟨a,b,J₀,J₁,X,Y,Z,inj,hx,hy,adj,left,right,flip,rfl⟩ := tag
  have law (v : H) : a (b v) = -(ζ : ℂ) • b (a v) := by
    apply inj
    have h := LinearMap.congr_fun (loc.commute X Y Z hx hy adj) (J₀ v)
    rw [Module.End.mul_apply, Module.End.mul_apply, right, left, left, flip] at h
    rw [map_smul]
    exact h
  rw [law, neg_smul, neg_add_cancel, inner_zero_right]

def Realizes (c : ℝ) (ζ : ℝ) (C : (Fin 4 → ℝ) → ℂ) : Prop :=
  ∀ x, 0 < interval x → ∃ p q, Outside R c p q ∧ Tagged L Ω p q ζ (C x)
end Modes
end
end Theory.PulseCausality
