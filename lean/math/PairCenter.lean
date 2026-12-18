import math.QuantumSystems
import math.PairStates

/-!
# Averaging symmetries of a pair

Product preparations span all the coordinates and product odds bound them.
We can average on the closure even when the model does not assume a closed cone.
The actual reversible changes retain their original domain and image.
-/

namespace Theory.PairCenter
open Set Matrix ThreeDimensions Turns TwoBits PairTables Symmetries
open scoped Matrix.Norms.Elementwise
noncomputable section

abbrev Products (S : Set (Pair 2)) : Prop :=
  ∀ x ∈ unitBall 2, ∀ y ∈ unitBall 2, (x, y, vecMulVec x y) ∈ S

variable {S : Set (Pair 2)}

def unitAxis (i : Coord 2) : Coord 2 → ℝ := Pi.single i 1

/-- The six marginal directions and nine correlation directions span. -/
theorem axes_span (W : Submodule ℝ (Pair 2))
    (h1 : ∀ i, (unitAxis i, 0, 0) ∈ W)
    (h2 : ∀ j, (0, unitAxis j, 0) ∈ W)
    (h3 : ∀ i j, (0, 0, vecMulVec (unitAxis i) (unitAxis j)) ∈ W) :
    W = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨x,y,T⟩
  have hd : (x,y,T) = (∑ i, x i • ((unitAxis i, 0, 0) : Pair 2)) +
      (∑ j, y j • ((0, unitAxis j, 0) : Pair 2)) +
      ∑ i, ∑ j, T i j • ((0, 0, vecMulVec (unitAxis i) (unitAxis j)) : Pair 2) := by
    ext <;> simp [unitAxis, -Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum,
      Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
  rw [hd]
  exact W.add_mem (W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (h1 i))
    (W.sum_mem fun j _ => W.smul_mem _ (h2 j)))
    (W.sum_mem fun i _ => W.sum_mem fun j _ => W.smul_mem _ (h3 i j))

theorem interior_products (hc : Convex ℝ S) (hp : Products S) : (interior S).Nonempty := by
  have hz : (0 : Coord 2 → ℝ) ∈ unitBall 2 := by simp [unitBall]
  have h0 : (0 : Pair 2) ∈ S := by
    change (0, 0, 0) ∈ S
    simpa using hp 0 hz 0 hz
  apply hc.interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0,h0⟩]
  let W := vectorSpan ℝ S
  have mem (v : Pair 2) (hv : v ∈ S) : v ∈ W := by
    simpa using vsub_mem_vectorSpan ℝ hv h0
  let e (i : Coord 2) : Coord 2 → ℝ := Pi.single i (1 : ℝ)
  have he (i) : e i ∈ unitBall 2 := by simp [unitBall, e]
  have h1 (i) : (e i, 0, 0) ∈ W := by simpa using mem _ (hp _ (he i) 0 hz)
  have h2 (j) : (0, e j, 0) ∈ W := by simpa using mem _ (hp 0 hz _ (he j))
  have h3 (i j) : (0, 0, vecMulVec (e i) (e j)) ∈ W := by
    simpa using W.sub_mem (W.sub_mem (mem _ (hp _ (he i) _ (he j))) (h1 i)) (h2 j)
  exact axes_span W h1 h2 h3

theorem compact_closure (hp : Nonneg S) : IsCompact (closure S) := by
  have hb : IsCompact {x : Coord 2 → ℝ | ∀ i, x i ∈ Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have ht : IsCompact {T : Matrix (Coord 2) (Coord 2) ℝ | ∀ i j, T i j ∈ Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite fun _ => isCompact_Icc)
  have h := hb.prod (hb.prod ht)
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  intro ω hω
  have bound (i j : Coord 2) :
      ω.1 i ∈ Icc (-1 : ℝ) 1 ∧ ω.2.1 j ∈ Icc (-1 : ℝ) 1 ∧ ω.2.2 i j ∈ Icc (-1 : ℝ) 1 := by
    let a : Coord 2 → ℝ := Pi.single i (1 : ℝ)
    let b : Coord 2 → ℝ := Pi.single j (1 : ℝ)
    have pp := hp ω hω a b (by simp [a]) (by simp [b])
    have pm := hp ω hω a (-b) (by simp [a]) (by simp [b])
    have mp := hp ω hω (-a) b (by simp [a]) (by simp [b])
    have mm := hp ω hω (-a) (-b) (by simp [a]) (by simp [b])
    simp [weight, a, b, Matrix.mulVec_neg] at pp pm mp mm
    simp only [mem_Icc]
    constructor <;> repeat' first | constructor | linarith
  exact ⟨fun i => (bound i i).1, fun j => (bound j j).2.1, fun i j => (bound i j).2.2⟩


private theorem rotation_fixed {x : Coord 2 → ℝ}
    (h : ∀ A ∈ rotationsThree, A *ᵥ x = x) : x = 0 := by
  funext i
  let e : Coord 2 → ℝ := Pi.single i 1
  obtain ⟨A, ha, he⟩ := rotations_transitiveRotations.transitive e (-e)
    (by simp [e]) (by simp [e])
  have hm := dotProduct_mulVec_swap A x e
  rw [he, h _ (rotations_transitiveRotations.transpose_mem _ ha)] at hm
  simp [e] at hm
  change x i = 0
  linarith

theorem local_fixed {ω : Pair 2}
    (h : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, localPair A B ω = ω) : ω = 0 := by
  have h1 := rotations_transitiveRotations.one_mem
  refine Prod.ext (rotation_fixed fun A ha => congrArg Prod.fst (h A ha 1 h1))
    (Prod.ext (rotation_fixed fun B hb => congrArg (fun w => w.2.1) (h 1 h1 B hb)) ?_)
  ext i j
  have ht : ω.2.2.col j = 0 := by
    apply rotation_fixed
    intro A ha
    have he : A * ω.2.2 * (1 : Matrix (Coord 2) (Coord 2) ℝ)ᵀ = ω.2.2 :=
      congrArg (fun w => w.2.2) (h A ha 1 h1)
    rw [transpose_one, Matrix.mul_one] at he
    exact congrArg (fun M => M.col j) he
  exact congrFun ht i

theorem preserves_closure {g : Pair 2 ≃ᵃ[ℝ] Pair 2} (hg : g '' S = S) :
    g '' closure S = closure S := by
  have he : g '' closure S = closure (g '' S) :=
    (AffineEquiv.toContinuousAffineEquiv g).toHomeomorph.image_closure S
  rwa [hg] at he

/-- The maximally mixed pair is fixed even if the allowed changes form
a proper subgroup of the full group of symmetries. -/
theorem symmetry_fixes_zero (hc : Convex ℝ S) (hp : Products S) (hn : Nonneg S)
    (hl : ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree,
      ∃ T : Pair 2 ≃ᵃ[ℝ] Pair 2, T '' S = S ∧ ∀ ω, T ω = localPair A B ω) :
    ∀ g : Symmetry (closure S), g.val 0 = 0 := by
  have hi := (interior_products hc hp).mono (interior_mono subset_closure)
  obtain ⟨c, -, hf⟩ := AffineBit.fixed_state (compact_closure hn) hi hc.closure
  have hz : c = 0 := by
    apply local_fixed
    intro A ha B hb
    obtain ⟨T,hT,he⟩ := hl A ha B hb
    rw [← he]
    exact hf ⟨T, preserves_closure hT⟩
  rwa [hz] at hf

theorem invariant_form (hs : IsCompact S) (hi : (interior S).Nonempty)
    (hf : ∀ g : Symmetry S, g.val 0 = 0) :
    ∃ B : Pair 2 →ₗ[ℝ] Pair 2 →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧
      (∀ v, v ≠ 0 → 0 < B v v) ∧ ∀ g : Symmetry S, ∀ u v, B (g.val u) (g.val v) = B u v := by
  have := symmetry_topologicalGroup hs hi
  have := symmetry_compactSpace hs hi
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Pair 2)))
  let e : Pair 2 ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq (R := ℝ) (Pair 2) E (by simp [E])).toContinuousLinearEquiv
  let ρ : Symmetry S →* (E →L[ℝ] E) :=
    e.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom.comp (AffineBit.linearPart S)
  have he (g : Symmetry S) (v : Pair 2) : ρ g (e v) = e (g.val v) := by
    change e (AffineBit.linearPart S g (e.symm (e v))) = _
    rw [e.symm_apply_apply]
    exact congrArg e (by simpa using AffineBit.centered_action hf g v)
  have hcont (v : E) : Continuous fun g => ρ g v := by
    obtain ⟨u, rfl⟩ := e.surjective v
    simp_rw [he]
    exact e.continuous.comp ((AffineBit.action_continuous S).comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨B,hb,hp,hinv⟩ := Averaging.exists_invariant_inner ρ hcont
  refine ⟨B.compl₁₂ e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap,
    fun u v => hb _ _, fun v hv => hp _ (by simpa using hv), fun g u v => ?_⟩
  change B (e (g.val u)) (e (g.val v)) = B (e u) (e v)
  rw [← he, ← he, hinv]

section Quantum
open QuantumReadings QuantumSystems BitCoords QuantumCone
open scoped ComplexOrder
local notation "C" => blochChart
local notation "L" => quantumTables 2 2
local notation "K" => labels.toAffineEquiv
local notation "I₂" => Fin 2 × Fin 2

theorem quantum_closed : IsClosed (pairStates C L K) := by
  let hi := model.inside
  let z := atOne C L K hi
  let f : (quantumSystem 4).Space →ₗ[ℝ] Matrix I₂ I₂ ℂ :=
    ⟨⟨unpack, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let T := f.toAffineMap.comp z
  have he : pairStates C L K = {w | ∀ x : I₂ → ℂ, 0 ≤ star x ⬝ᵥ (T w *ᵥ x)} := by
    ext w
    have hm : w ∈ pairStates C L K ↔ z w ∈ (quantumSystem 4).cone := by
      constructor
      · rintro ⟨a,ha,rfl⟩
        unfold z
        rw [atOne_triple C L K hi ha.2]
        exact ha.1
      · intro h
        exact ⟨z w, ⟨h, (atOne_spec C L K hi w).1⟩, (atOne_spec C L K hi w).2⟩
    rw [hm, unpack_cone, Matrix.posSemidef_iff_dotProduct_mulVec,
      and_iff_right (unpack_hermitian _)]
    rfl
  rw [he, ofPred_forall]
  have hT := T.continuous_of_finiteDimensional
  exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)

theorem quantum_regular : RegularBase C L K := by
  have hp : Nonneg (pairStates C L K) := by
    rw [pairStates_eq]
    exact weight_nonneg_of_products qubitPairs_products
  exact ⟨quantum_closed.closure_eq ▸ compact_closure hp,
    interior_products (pairStates_convex _ _ _)
      (fun _ hx _ hy => product_mem_pairStates C L K labels_ball hx hy)⟩

end Quantum

end
end Theory.PairCenter
