import FromAxioms.MeasurementMixtures
import FromAxioms.PerfectReadout

/-! # Extending a binary test from the omitted-outcome face -/
namespace FromAxioms.TestExtension
open FromAxioms Matrix
open FromAxioms.StateAutomorphisms FromAxioms.KadisonWigner FromAxioms.UnitaryActions
open FromAxioms.StateEffects FromAxioms.ModelOperations FromAxioms.LevelFace
open FromAxioms.StateCount FromAxioms.ManyTables FromAxioms.QuantumTheory
open FromAxioms.Universal FromAxioms.ManyBitPauli
open FromAxioms.OmitOutcome
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 800000

open FromAxioms.MeasurementMixtures
variable {F : ℕ → StateCount.System} (O : Family F) {k : ℕ}

/-- Pull a physical test back through the chart and represent its
probabilities by a matrix effect. -/
theorem as_effect {S : StateCount.System} (L : Operations S.Space)
    (w : Apart.Weight S) (hw : L.states = Apart.base w)
    {n : ℕ} {C : S.Space →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hs : Set.BijOn C L.states (densities (Fin n)))
    (f : Module.Dual ℝ S.Space) (hf : f ∈ L.effects) :
    ∃ E, Effect E ∧ ∀ x ∈ L.states, f x = odds E (C x) := by
  have inj := faithful w (D := C) (hw ▸ hs)
  let T := (f ∘ₗ C.leftInverse).toAffineMap
  have inv (x) : T (C x) = f x := by
    change f (C.leftInverse (C x)) = f x
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  obtain ⟨E,he,eq⟩ := affine_effect T (by
    intro X hX
    obtain ⟨x,hx,rfl⟩ := hs.surjOn hX
    rw [inv]
    exact L.valid f hf hx)
  exact ⟨E,he,fun x hx => (inv x).symm.trans (eq (hs.mapsTo hx))⟩

/-- Test extension for every complete distinguishing readout and every embedding
satisfying A15 for its omitted outcome. No change of embedding is allowed. -/
theorem extend_on_face (hk : 1 ≤ k)
    (base : ∀ N, 1 ≤ N → ∃ w : Apart.Weight (F N), (O N).states = Apart.base w)
    (chart : Charted O (k+1))
    (x : Fin (k+1) → (F (k+1)).Space) (p : Fin (k+1) → Module.Dual ℝ (F (k+1)).Space)
    (hx : ∀ i, x i ∈ (O (k+1)).states) (hp : ∀ i, p i ∈ (O (k+1)).effects)
    (read : ∀ i j, p i (x j) = if i = j then 1 else 0)
    (j : (F k).Space →ₗ[ℝ] (F (k+1)).Space)
    (h15 : SourceNode.A15 (O k) (O (k+1)) (p 0) j) :
    SourceNode.test_extension (O k) (O (k+1)) j := by
  obtain ⟨w,hw⟩ := base (k+1) (by omega)
  obtain ⟨v,hv⟩ := base k hk
  obtain ⟨C,hc,all⟩ := chart
  choose E he val using fun i => as_effect (O (k+1)) w hw hc _ (hp i)
  obtain ⟨U,hu,eq⟩ := PerfectReadout.complete (fun i => C (x i)) E (fun i => hc.mapsTo (hx i)) he
    (fun i j => (val i _ (hx j)).symm.trans (read i j))
  let B := conjN Uᴴ ∘ₗ C
  have hunit : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose,mul_eq_one_comm]; exact hu
  have hb : Set.BijOn B (O (k+1)).states (densities (Fin (k+1))) := by
    refine ⟨fun y hy => (conjN_onto hunit).subset ⟨_,hc.mapsTo hy,rfl⟩,?_,?_⟩
    · intro y hy z hz eq'
      apply hc.injOn hy hz
      exact (conjN_inv hunit _).symm.trans ((congrArg (conjN (Uᴴ)ᴴ) eq').trans (conjN_inv hunit _))
    · intro Y hY
      obtain ⟨X,hX,hX'⟩ := (conjN_onto hunit).symm.subset hY
      obtain ⟨z,hz,rfl⟩ := hc.surjOn hX
      exact ⟨z,hz,hX'⟩
  have diag (y) (hy : y ∈ (O (k+1)).states) : p 0 y = (B y 0 0).re := by
    rw [val _ _ hy,eq]
    change (conjN U (basisP 0) * C y).trace.re = (conjN Uᴴ (C y) 0 0).re
    rw [conjN_apply,conjN_apply,conjTranspose_conjTranspose,Matrix.mul_assoc,
      Matrix.mul_assoc,trace_mul_comm U,Matrix.mul_assoc,basisP_eq,trace_single_mul,one_smul]
  let e := keep (Equiv.refl (Fin (k+1)))
  have face : ⇑j '' (O k).states = {y ∈ (O (k+1)).states | (B y * outside e).trace = 0} := by
    rw [h15.2]
    ext y
    simp only [Set.mem_ofPred_eq,e,lost,Equiv.refl_symm,Equiv.refl_apply]
    refine and_congr_right fun hy => ?_
    rw [diag _ hy]
    have h0 := (Complex.nonneg_iff.mp ((hb.mapsTo hy).1.diag_nonneg (i := 0))).2
    exact ⟨fun h => Complex.ext h h0.symm,fun h => congrArg Complex.re h⟩
  let L := block e ∘ₗ B ∘ₗ j
  have hj {z} (hz : z ∈ (O k).states) : j z ∈ (O (k+1)).states :=
    (face.subset ⟨z,hz,rfl⟩).1
  have same (z) (hz : z ∈ (O k).states) :
      L z ∈ densities (Fin k) ∧ padN e (L z) = B (j z) := by
    have hm : B (j z) ∈ levelsFace e :=
      ⟨hb.mapsTo (hj hz),(face.subset ⟨z,hz,rfl⟩).2⟩
    rw [levelsFace_eq] at hm
    obtain ⟨X,hX,hX'⟩ := hm
    change block e (B (j z)) ∈ _ ∧ padN e (block e (B (j z))) = _
    rw [← hX',block_pad]
    exact ⟨hX,rfl⟩
  have hl : Set.BijOn L (O k).states (densities (Fin k)) := by
    refine ⟨fun z hz => (same z hz).1,fun z hz y hy hh => ?_,?_⟩
    · exact h15.1 hz hy (hb.injOn (hj hz) (hj hy)
        (by rw [← (same z hz).2,← (same y hy).2,hh]))
    intro X hX
    obtain ⟨y,hy,hy'⟩ := hb.surjOn (pad_mem e hX)
    have hm : y ∈ ⇑j '' (O k).states := face.symm.subset ⟨hy,by rw [hy',pad_outside,trace_zero]⟩
    obtain ⟨z,hz,rfl⟩ := hm
    exact ⟨z,hz,pad_injective e ((same z hz).2.trans hy')⟩
  intro g hg
  obtain ⟨P,hP,ep⟩ := as_effect (O k) v hv hl g hg
  refine ⟨odds (padN e P) ∘ₗ B,all _ (fun y hy => valid (pad_effect e hP) (hb.mapsTo hy)),?_⟩
  intro z hz
  rw [LinearMap.comp_apply,← (same z hz).2,probability,block_pad,ep _ hz]

/-- The remaining clauses are A15, A16, A17 and A18. All four
are witnessed by one and the same embedding. -/
def Subspaces : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (x : Fin (k+1) → (F (k+1)).Space) (p : Fin (k+1) → Module.Dual ℝ (F (k+1)).Space),
    (∀ i, x i ∈ (O (k+1)).states) → (∀ i, p i ∈ (O (k+1)).effects) →
    (∀ i j, p i (x j) = if i = j then 1 else 0) →
    (∀ y ∈ (O (k+1)).states, ∑ i, p i y = 1) →
    ∃ j, SourceNode.A15 (O k) (O (k+1)) (p 0) j ∧
      SourceNode.A16 (O k) (O (k+1)) j ∧ SourceNode.A17 (O k) (O (k+1)) j ∧
      SourceNode.A18 (O k) (O (k+1)) j

theorem faces (rem : Subspaces O) : MeasurementMixtures.Faces O := by
  intro n hn x p hx hp hread hsum
  obtain ⟨j,h15,h16,_,_⟩ := rem n hn x p hx hp hread hsum
  exact ⟨j,h15,h16⟩

open FromAxioms.ThreeDimensions FromAxioms.TwoBits FromAxioms.PairFromModel
open FromAxioms.QubitFromModel FromAxioms.Turns
open FromAxioms.MeasurementMixtures
variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  (M : Model ρ S F H) [IsTopologicalGroup G] [CompactSpace G]

/-- Test extension holds for every proposed face chart, even without A17 or A18. -/
theorem test_extension (hf : Faces O)
    (base : ∀ N, 1 ≤ N → ∃ w : Apart.Weight (F N), (O N).states = Apart.base w)
    (ext : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      QuantumLinks.PairPaths (M.states K) (M.changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Wiring M O K)
    (hk : 1 ≤ k)
    (x : Fin (k+1) → (F (k+1)).Space) (p : Fin (k+1) → Module.Dual ℝ (F (k+1)).Space)
    (hx : ∀ i, x i ∈ (O (k+1)).states) (hp : ∀ i, p i ∈ (O (k+1)).effects)
    (read : ∀ i j, p i (x j) = if i = j then 1 else 0)
    (j : (F k).Space →ₗ[ℝ] (F (k+1)).Space)
    (h15 : SourceNode.A15 (O k) (O (k+1)) (p 0) j) :
    SourceNode.test_extension (O k) (O (k+1)) j :=
  extend_on_face O hk base
    (MeasurementMixtures.all_charts M O hf base ext paths wire _ (by omega))
    x p hx hp read j h15

/-- Measurement mixtures and test extension are supplied by proofs. The conclusion is the original
all-levels theorem, including both tests and reversible changes. -/
theorem reconstruct (rem : Subspaces O)
    (base : ∀ N, 1 ≤ N → ∃ w : Apart.Weight (F N), (O N).states = Apart.base w)
    (ext : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      QuantumLinks.PairPaths (M.states K) (M.changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Wiring M O K)
    (idle : SourceNode.A13 M.tables O) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed O N := by
  refine MeasurementMixtures.reconstruct M O ?_ base ext paths wire idle
  intro n hn x p hx hp hread hsum
  obtain ⟨j,h15,h16,h17,h18⟩ := rem n hn x p hx hp hread hsum
  have hextend := test_extension O M (faces O rem) base ext paths wire hn x p hx hp hread j h15
  exact ⟨j,(SourceNode.same_embedding _ _ _ _).mpr ⟨h15,hextend,h16,h17,h18⟩⟩

end
end FromAxioms.TestExtension
