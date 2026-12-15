import FromAxioms.KadisonWigner
import FromAxioms.PairStates

/-!
# W1 and W2 in either chart of a pair

Choose coordinates once for the whole state set. In the reflected case we
conjugate the action by the mirror on the second bit. The implementation
formula holds on every Hermitian matrix of trace one, including those
outside the state set.
-/

namespace FromAxioms.PairWigner

open Matrix ThreeDimensions TwoBits Turns PairPauli StateAutomorphisms KadisonWigner
open scoped ComplexOrder
noncomputable section

abbrev Index := Fin 2 × Fin 2
abbrev Mat := Matrix Index Index ℂ
abbrev Chart := Pair 2 ≃ₗ[ℝ] Pair 2

/-- Both branches of the pair reconstruction choose a single chart for every change. -/
theorem choose_chart {S : Set (Pair 2)}
    (hs : S = qubitPairs ∨ localPair 1 (aboutPole !![1, 0; 0, -1]) '' S = qubitPairs) :
    ∃ J : Chart, (J = LinearEquiv.refl ℝ _ ∨ J = PairStates.mEquiv) ∧
      ⇑J '' S = qubitPairs := by
  rcases hs with h | h
  · exact ⟨LinearEquiv.refl ℝ _, Or.inl rfl, by change id '' S = _; rwa [Set.image_id]⟩
  · exact ⟨PairStates.mEquiv, Or.inr rfl, h⟩

def inChart (J : Chart) (g : Pair 2 →ᵃ[ℝ] Pair 2) : Pair 2 →ᵃ[ℝ] Pair 2 :=
  J.toLinearMap.toAffineMap.comp (g.comp J.symm.toLinearMap.toAffineMap)

theorem chart_onto {S : Set (Pair 2)} {J : Chart} (hj : ⇑J '' S = qubitPairs)
    {g : Pair 2 →ᵃ[ℝ] Pair 2} (hg : ⇑g '' S = S) :
    ⇑(inChart J g) '' qubitPairs = qubitPairs := by
  change (⇑J ∘ ⇑g ∘ ⇑J.symm) '' qubitPairs = _
  have hi : ⇑J.symm '' qubitPairs = S := by
    rw [← hj, Set.image_image]
    simp only [LinearEquiv.symm_apply_apply, Set.image_id']
  rw [Set.image_comp, Set.image_comp, hi, hg, hj]

def liftChange (g : Pair 2 →ᵃ[ℝ] Pair 2) : Mat →ᵃ[ℝ] Mat :=
  pairAffine.comp (g.comp PairStates.blochPairL.toAffineMap)

theorem lift_read (g : Pair 2 →ᵃ[ℝ] Pair 2) (A : Mat) :
    blochPair (liftChange g A) = g (blochPair A) :=
  blochPair_pairMatrix _

theorem lift_onto {g : Pair 2 →ᵃ[ℝ] Pair 2} (hg : ⇑g '' qubitPairs = qubitPairs) :
    ⇑(liftChange g) '' densities Index = densities Index := by
  apply Set.Subset.antisymm
  · rintro _ ⟨A, hA, rfl⟩
    refine ⟨(mem_qubitPairs_iff (pairMatrix_isHermitian (g (blochPair A)))
      (trace_pairMatrix _)).mp ?_, trace_pairMatrix _⟩
    rw [blochPair_pairMatrix, ← hg]
    exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  · intro A hA
    have hb : blochPair A ∈ qubitPairs := ⟨A, hA, rfl⟩
    obtain ⟨_, ⟨B, hB, rfl⟩, he⟩ := (show blochPair A ∈ ⇑g '' qubitPairs by rwa [hg])
    refine ⟨B, hB, eq_of_blochPair_eq (pairMatrix_isHermitian _) hA.1.isHermitian
      ((trace_pairMatrix _).trans hA.2.symm) ?_⟩
    exact (lift_read g B).trans he

/-- W1 applies even when the second bit has to be reflected first. -/
theorem pair_keeps_overlap {S : Set (Pair 2)} {J : Chart} (hj : ⇑J '' S = qubitPairs)
    {g : Pair 2 →ᵃ[ℝ] Pair 2} (hg : ⇑g '' S = S)
    {A B : Mat} (ha : A ∈ densities Index) (hb : B ∈ densities Index) :
    let f := liftChange (inChart J g)
    f A ∈ densities Index ∧ f B ∈ densities Index ∧
    blochPair (f A) = J (g (J.symm (blochPair A))) ∧
    blochPair (f B) = J (g (J.symm (blochPair B))) ∧
    (f A * f B).trace = (A * B).trace := by
  have h := lift_onto (chart_onto hj hg)
  refine ⟨?_, ?_, lift_read _ _, lift_read _ _, affine_keeps_overlap h ha hb⟩
  · rw [← h]; exact ⟨A, ha, rfl⟩
  · rw [← h]; exact ⟨B, hb, rfl⟩

/-- A single matrix implements the change in the chosen chart. -/
theorem pair_change_eq {g : Pair 2 →ᵃ[ℝ] Pair 2} (hg : ⇑g '' qubitPairs = qubitPairs) :
    ∃ U : Mat, Uᴴ * U = 1 ∧
      ((∀ A : Mat, A.IsHermitian → A.trace = 1 →
        g (blochPair A) = blochPair (U * A * Uᴴ)) ∨
       (∀ A : Mat, A.IsHermitian → A.trace = 1 →
        g (blochPair A) = blochPair (U * Aᵀ * Uᴴ))) := by
  obtain ⟨U, hu, h⟩ := eq_conj_or_conj_transpose _ (linearize_onto (lift_onto hg))
  refine ⟨U, hu, ?_⟩
  rcases h with h | h
  · left
    intro A ha ht
    rw [← lift_read, ← linearize_apply _ ht, h A ha]
  · right
    intro A ha ht
    rw [← lift_read, ← linearize_apply _ ht, h A ha]

theorem pair_wigner {S : Set (Pair 2)} {J : Chart} (hj : ⇑J '' S = qubitPairs)
    {g : Pair 2 →ᵃ[ℝ] Pair 2} (hg : ⇑g '' S = S) :
    ∃ U : Mat, Uᴴ * U = 1 ∧
      ((∀ A : Mat, A.IsHermitian → A.trace = 1 →
        J (g (J.symm (blochPair A))) = blochPair (U * A * Uᴴ)) ∨
       (∀ A : Mat, A.IsHermitian → A.trace = 1 →
        J (g (J.symm (blochPair A))) = blochPair (U * Aᵀ * Uᴴ))) :=
  pair_change_eq (chart_onto hj hg)

end
end FromAxioms.PairWigner

