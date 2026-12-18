import math.TableLocality
import math.LevelIdentification

/-!
# Reconstruction in the coordinates of a counted register

The local charts use the same bit, with a possible relabeling fixing
the pole. Compatibility on overlapping pairs, positivity of the zero
outcome, face restriction and processing are operational inputs.
-/
namespace Theory.RegisterModel
open Matrix StateCount ManyBitPauli ManyTables ModelOperations TableLocality
open LevelFace PairGates PairWigner ManyBits KadisonWigner StateAutomorphisms
open ThreeDimensions TwoBits BitCoords PairTables QuantumReadings QuantumCone
open scoped ComplexOrder
noncomputable section

variable {F : ℕ → System} {T : Tables F} {b : Sites F} {n : ℕ}
  {D : PairFromModel.Changes} {J : Chart}

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set V}

/-- The same bit chart up to a relabeling that preserves the ball and its pole. -/
def Aligned (C : WeightedChart (F 2) S) (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (b : Sites F) : Prop :=
  ∀ i, ∃ L : (Coord 2 → ℝ) ≃ᵃ[ℝ] (Coord 2 → ℝ),
    ⇑L '' unitBall 2 = unitBall 2 ∧ L (pole 2) = pole 2 ∧
    ∀ x a, C.coords x = (1,a) → blochChart.coords (b i x) = (1,labels.symm (L (K a)))

theorem zero_site {C : WeightedChart (F 2) S} {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)}
    (hk : ⇑K '' S = unitBall 2) (hb : Aligned C K b) (i : ℕ) :
    ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2) := by
  obtain ⟨L,_,hl,he⟩ := hb i
  obtain ⟨a,ha,hp⟩ := hk.symm.subset (show pole 2 ∈ unitBall 2 from pole_dotProduct_pole.le)
  obtain ⟨x,hx,hx'⟩ := C.image.symm.subset (show ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S,
    ((1 : ℝ),a) = t • ((1 : ℝ),y) from ⟨1,zero_le_one,a,ha,(one_smul _ _).symm⟩)
  have h := he x a hx'
  rw [hp,hl] at h
  let z : (quantumSystem 2).Space := ⟨basisP 0,(mem_span_iff _).mpr (basisP_hermitian _)⟩
  have hz : blochChart.coords z = (1,labels.symm (pole 2)) := by
    apply Prod.ext
    · change (qubitCoords (basisP 0)).1 = _
      simp [qubitCoords,basisP_eq]
    · apply labels.injective
      dsimp only; rw [labels.apply_symm_apply]
      change labels (toEuclidean (qubitCoords (basisP 0)).2) = _
      ext (u|k)
      · simp [qubitCoords,basisP_eq,labels,axes,pole]; rfl
      · fin_cases k <;> simp [qubitCoords,basisP_eq,labels,axes,pole] <;> rfl
  exact ⟨x,hx,congrArg Subtype.val (System.injective _ blochChart.faithful (h.trans hz.symm))⟩

end

/-- A face of four selected readings carries the pair operations. -/
def Restriction (O : Operations (F (size n)).Space) (C : (F (size n)).Space →ₗ[ℝ] Register (n+1))
    (e : Index ↪ Bits (n+1)) (D : PairFromModel.Changes) (J : Chart) : Prop :=
  ∀ f ∈ O.changes, ∀ g : Mat → Mat, g '' densities Index = densities Index →
    (∀ A ∈ densities Index, ∀ x ∈ O.states, C x = padN e A → C (f x) = padN e (g A)) →
    ∃ R ∈ D, Runs J R g

structure ConsistentTables (T : Tables F) (b : Sites F) (n : ℕ)
    (D : PairFromModel.Changes) (J : Chart) (O : Operations (F (size n)).Space) : Prop where
  normalized : O.states = preparations T b n
  nonneg : ∀ x ∈ O.states, 0 ≤ (matrix T b n x 0 0).re
  localPair : CompatibleCharts T b n D J O.changes
  restriction : ∃ e, Restriction O (matrix T b n) e D J
  processing : Processing O (matrix T b n)

/-- Local two-bit universality and positivity of the single zero word
determine both the state set and all unitary gates at this size. No
restriction to a face or processing of effects enters this step. -/
theorem states_of_pairs {O : Operations (F (size n)).Space} (hn : 1 ≤ n)
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    (normalized : O.states = preparations T b n)
    (nonnegative : ∀ x ∈ O.states, 0 ≤ (matrix T b n x 0 0).re)
    (hl : PairLocality (⇑(matrix T b n) '' O.states) (changes O (matrix T b n))) :
    ⇑(matrix T b n) '' O.states = densities (Bits (n+1)) ∧
      AllGates (densities (Bits (n+1))) (changes O (matrix T b n)) := by
  let C := matrix T b n
  have hg := laws O C (matrix_injective T b n)
  have hc : Convex ℝ O.states := normalized.symm ▸ convex_preparations T b n
  have hh : ∀ A ∈ ⇑C '' O.states, A.IsHermitian ∧ A.trace = 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [normalized] at hx
    exact ⟨matrix_hermitian T b x,trace_one T b hx⟩
  have hp : ∀ A ∈ ⇑C '' O.states, 0 ≤ (A * basisP (0 : Bits (n+1))).trace.re := by
    rintro _ ⟨x,hx,rfl⟩
    rw [trace_mul_comm,basisP_eq,trace_single_mul,one_smul]
    exact nonnegative x hx
  have hz : basisP (0 : Bits (n+1)) ∈ ⇑C '' O.states := by
    rw [normalized]; exact zero_prepared T b n h0
  obtain ⟨hs,hall⟩ := manyBits_states_eq (by omega) hg hl (hc.linear_image C) hh hz hp
  rw [hs] at hall
  exact ⟨hs,hall⟩

theorem register {O : Operations (F (size n)).Space} (hn : 1 ≤ n)
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    (hd : PairGroup.Exact D J) (h : ConsistentTables T b n D J O) :
    Identifies O (matrix T b n) := by
  let C := matrix T b n
  let G := changes O C
  have hi := matrix_injective T b n
  have hg : Laws (⇑C '' O.states) G := laws O C hi
  have hl : PairLocality (⇑C '' O.states) G := by
    intro i j hij U hu
    obtain ⟨g,hg',he⟩ := gate_on_tables h.localPair hd hij hu
    obtain ⟨f,hf,hf'⟩ := lift_change O C hi hg'
    refine ⟨f,hf,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (hf' x).trans (he x)
  obtain ⟨hs,hall⟩ := states_of_pairs hn h0 h.normalized h.nonneg hl
  rw [hs] at hg
  obtain ⟨e,he⟩ := h.restriction
  have hr : RestrictsPair G (padN e) D J := by
    rintro f ⟨g,hg',hf⟩ q hq hq'
    apply he g hg' q hq
    intro A ha x hx e'
    exact (hf x hx).symm.trans (by rw [e', hq' A ha])
  have hg' := manyBits_group_eq hg hall hd (fun _ ha => pad_mem e ha) (pad_transpose e) hr
  exact identifies O C hi hs hg' (exact_effects O C hi hs hall h.processing)

end
end Theory.RegisterModel
