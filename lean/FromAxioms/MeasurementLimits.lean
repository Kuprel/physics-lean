import FromAxioms.QuantumTheory
import FromAxioms.Measurement

/-!
# What follows about records in a reconstructed system

Even on the actual set of reconstructed preparations, two isometric
recordings agree on every probability but disagree on the state after
a certain outcome. No function of the initial state, all the probabilities
and the selected outcome can reproduce both. Also an affine deterministic
readout on a convex preparation set must be constant.
-/
namespace FromAxioms.MeasurementLimits
open Matrix Composite Measurement StateCount ThreeDimensions Turns TwoBits PairTables PairFromModel
open QubitFromModel PairGates PairWigner PairGroup ManyTables ManyBitPauli
open RegisterModel ModelOperations SelectedLevels LevelFace QuantumTheory
open scoped ComplexOrder
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Instrument := Bool → Mat

variable {F : ℕ → System} (O : Family F)

def table (C : (F 2).Space →ₗ[ℝ] Mat) (K : Instrument) (x : (F 2).Space) (i : Bool) :=
  ptraceA (record K (C x)) i i

def Recover (C : (F 2).Space →ₗ[ℝ] Mat) : Prop :=
  ∃ rule : ((F 2).Space → Bool → ℂ) → (F 2).Space → Bool → Mat,
    ∀ K : Instrument, (writer K)ᴴ * writer K = 1 →
    ∀ x ∈ (O 2).states, ∀ i, table C K x i = 1 →
      rule (table C K) x i = conditioned K (C x) i

theorem no_recovery (C : (F 2).Space →ₗ[ℝ] Mat) (hc : Identifies (O 2) C) :
    ¬Recover O C := by
  obtain ⟨P,K,_,hp,hk,he,M,hm,ht,ho,hne⟩ := same_odds_different_states
  obtain ⟨x,hx,hM⟩ := hc.states.surjOn (show M ∈ _ from ⟨hm,ht⟩)
  have same : table C K = table C P := by
    funext y i
    exact he (C y) i
  have prob : table C P x true = 1 := by
    unfold table
    rwa [hM]
  rintro ⟨rule,ok⟩
  have a := ok K hk x hx true (by rwa [same])
  have b := ok P hp x hx true prob
  rw [hM,same] at a
  rw [hM] at b
  exact hne (a.symm.trans b)

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}

theorem operational (M : Model ρ S F H) (h : QuantumTheory.Inputs M O) :
    ∃ C : (F 2).Space →ₗ[ℝ] Mat, Identifies (O 2) C ∧ ¬ Recover O C := by
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := quantum_theory_from_axioms M O h
  obtain ⟨C,hc⟩ := hr 2 (by decide)
  exact ⟨C,hc,no_recovery O C hc⟩

section Mixtures
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem deterministic_affine {X : Set W} (conv : Convex ℝ X) (f : W →ᵃ[ℝ] ℝ)
    (definite : ∀ x ∈ X, f x = 0 ∨ f x = 1)
    {x y : W} (hx : x ∈ X) (hy : y ∈ X) : f x = f y := by
  have hm := definite _ (conv hx hy (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  have he : f ((1/2:ℝ) • x + (1/2:ℝ) • y) = (1/2:ℝ) * f x + (1/2:ℝ) * f y := by
    have ha (w : W) : f w = f.linear w + f 0 := by
      simpa only [vadd_eq_add,add_zero] using f.map_vadd (0 : W) w
    rw [ha,ha x,ha y,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rcases definite x hx with h|h <;> rcases definite y hy with g|g <;> rcases hm with u|u <;>
    linarith

end Mixtures
end
end FromAxioms.MeasurementLimits
