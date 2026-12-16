import FromAxioms.FieldLocality
import FromAxioms.PulseStatistics

/-!
# Using field locality in the spin-statistics arguments

The causal law supplies one speed. Matching supports of a particular
field model to laboratory regions at that speed is a geometric input.
The pulses and mode calibrations remain properties of the field model.
-/
namespace FromAxioms.PulseCausality
noncomputable section
open SourceNode FieldLocality ModelOperations LabInterference ObserverSpectrum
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

/-- The binary probabilities in the existing pulse experiment agree. -/
theorem no_disturbance (forward : A20 S.dt) (record : A20.field S (paired φ K))
    (speed : A21 S.dt S.dist) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (S.dist i l : ℝ) ≤ c * S.dt i l) ∧
      (Separated S c φ.sep → PulseStatistics.no_disturbance φ K D) := by
  obtain ⟨c,hc,bound,loc⟩ := spacelike_commutation S _ forward record speed
  refine ⟨c,hc,bound,?_⟩
  intro sep f a g b hfg hab hfb hag U hu V hv x hx z hz r hr t ht er et
  rw [frequency D ht et, frequency D hr er]
  exact (loc _ _ (sep f a g b hfg hab hfb hag)).fringe U hu V hv x hx z hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℂ F]
    (M : Multiplet ι F H E n)

include D in
/-- The paired-field proof with its no-disturbance premise discharged. -/
theorem general_spin_statistics (P : PulseStatistics.Controls (field M))
    (T : Translations (field M)) (forward : A20 S.dt)
    (record : A20.field S (paired (field M) P)) (speed : A21 S.dt S.dist)
    (ha : ∀ i, M.adj (M.adj i) = i)
    (hu : ∀ i, M.up (M.adj i) = M.up i) (hd : ∀ i, M.down (M.adj i) = M.down i)
    (active : ∃ i v, M.X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests (field M) i)) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (S.dist i l : ℝ) ≤ c * S.dt i l) ∧
      (Separated S c M.sep → ∀ i j f g, M.sep f g →
        (Even n → M.X i f * M.X j g = M.X j g * M.X i f) ∧
        (Odd n → M.X i f * M.X j g = -(M.X j g * M.X i f))) := by
  obtain ⟨c,hc,bound,nd⟩ := no_disturbance S (field M) P D forward record speed
  exact ⟨c,hc,bound,fun sep =>
    PulseStatistics.general_spin_statistics D M P T (nd sep) ha hu hd active⟩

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

/-- Pass from the field experiments to the existing free-field proof.
The field form, frame law and laboratory implementation are still inputs. -/
theorem free_statistics (forward : A20 R.dt) (record : A20.field R L)
    (speed : A21 R.dt R.dist) (C D : (Fin 4 → ℝ) → ℂ) (κ lam : ℂ) (ε ζ : ℝ)
    (hF : GivenField C D κ lam ε ζ)
    (hD : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
      ∀ x, D (Λ *ᵥ x) = D x)
    (hε : ε = 1 ∨ ε = -1) (hζ : ζ = 1 ∨ ζ = -1) :
    ∃ c : ℝ, 0 < c ∧ (∀ i l, (R.dist i l : ℝ) ≤ c * R.dt i l) ∧
      (Realizes R L Ω c ζ C → Microcausal C ∧ ζ * ε = -1 ∧ ‖κ‖ = ‖lam‖) := by
  obtain ⟨c,hc,bound,loc⟩ := spacelike_commutation R L forward record speed
  refine ⟨c,hc,bound,fun model => ?_⟩
  have causal : Microcausal C := by
    intro x hx
    obtain ⟨p,q,far,tag⟩ := model x hx
    exact contraction R L Ω (loc p q far) tag
  exact ⟨causal,statistics_from_microcausality _ _ _ _ _ _ causal hF hD hε hζ⟩

end Modes

end
end FromAxioms.PulseCausality
