import FromAxioms.ParticleConfigurations
import FromAxioms.PolygonalLoops
import FromAxioms.ExchangePhases

/-!
# Exchange in three or more spatial dimensions

The labelled configuration space is path connected in dimension two.
From three dimensions up, every polygonal loop admits a cone through
collision-free configurations. For each edge and each pair of labels,
only the span of two relative positions needs to be avoided.
-/

namespace FromAxioms.SpatialExchange

open Set Module ParticleConfigurations
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem line_proper (h : 2 ≤ finrank ℝ E) (x : E) :
    Submodule.span ℝ {x} ≠ ⊤ := by
  classical
  intro he
  have a := finrank_span_le_card (R := ℝ) ({x} : Set E)
  rw [he, finrank_top] at a
  simp at a
  omega

private theorem plane_proper (h : 3 ≤ finrank ℝ E) (x y : E) :
    Submodule.span ℝ {x, y} ≠ ⊤ := by
  classical
  intro he
  have a := finrank_span_le_card (R := ℝ) ({x, y} : Set E)
  rw [he, finrank_top] at a
  by_cases eq : x = y
  · simp [eq] at a
    omega
  · simp [eq] at a
    omega

/-- Place all labels along a direction outside a finite union of proper
subspaces. Distinct labels then have differences outside every subspace. -/
private theorem avoid {J : Type*} [Finite J] (hd : 2 ≤ finrank ℝ E)
    (A : J → Submodule ℝ E) (ha : ∀ i, A i ≠ ⊤) :
    ∃ z : Fin n → E, Function.Injective z ∧
      ∀ i j, i ≠ j → ∀ k, z i - z j ∉ A k := by
  let B : Option J → Submodule ℝ E := fun k => k.elim (Submodule.span ℝ {(0 : E)}) A
  have hb : ∀ i, B i ≠ ⊤ := by
    rintro (_|i)
    · exact line_proper hd 0
    · exact ha i
  obtain ⟨e, he⟩ := Submodule.exists_forall_notMem_of_forall_ne_top B hb
  let z : Fin n → E := fun i => (i.val : ℝ) • e
  have hn (i j : Fin n) (h : i ≠ j) (k : Option J) : z i - z j ∉ B k := by
    have c : (i.val : ℝ) - j.val ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show i.val ≠ j.val from fun e => h (Fin.ext e)))
    unfold z
    rw [← sub_smul, (B k).smul_mem_iff c]
    exact he k
  refine ⟨z, fun i j eq => ?_, fun i j h k => hn i j h (some k)⟩
  by_contra h
  apply hn i j h none
  rw [eq, sub_self]
  exact (B none).zero_mem

/-- A collision on a straight segment would force the corresponding
relative positions into the same linear subspace. -/
private theorem visible {z y : Fin n → E} (hy : Function.Injective y)
    (a : ∀ i j, i ≠ j → ∃ S : Submodule ℝ E, z i - z j ∉ S ∧ y i - y j ∈ S) :
    segment ℝ z y ⊆ {u : Fin n → E | Function.Injective u} := by
  rintro _ ⟨s, t, _, _, h, rfl⟩ i j eq
  by_contra hn
  obtain ⟨S, hz, hmem⟩ := a i j hn
  by_cases hs : s = 0
  · have ht : t = 1 := by linarith
    exact hn (hy (by simpa [hs, ht] using eq))
  apply hz
  apply (S.smul_mem_iff hs).mp
  have he : s • (z i - z j) = -(t • (y i - y j)) := by
    simp only [Pi.add_apply, Pi.smul_apply] at eq
    rw [smul_sub, smul_sub, eq_neg_iff_add_eq_zero,
      show s • z i - s • z j + (t • y i - t • y j) =
        (s • z i + t • y i) - (s • z j + t • y j) by abel, eq, sub_self]
  rw [he]
  exact S.neg_mem (S.smul_mem _ hmem)

private theorem connected (n : ℕ) (hd : 2 ≤ finrank ℝ E) :
    IsPathConnected {u : Fin n → E | Function.Injective u} := by
  obtain ⟨z, hz, _⟩ := avoid (n := n) hd (fun _ : Unit => Submodule.span ℝ {(0 : E)})
    (fun _ => line_proper hd 0)
  refine isPathConnected_iff.mpr ⟨⟨z, hz⟩, fun x hx y hy => ?_⟩
  let v : Bool → Fin n → E := fun b => if b then y else x
  let A := fun k : Bool × Fin n × Fin n => Submodule.span ℝ {v k.1 k.2.1 - v k.1 k.2.2}
  obtain ⟨w, _, hw⟩ := avoid (n := n) hd A (fun _ => line_proper hd _)
  have leg (b) (hb : Function.Injective (v b)) :
      JoinedIn {u : Fin n → E | Function.Injective u} w (v b) := by
    refine ⟨Path.segment w (v b), fun t => ?_⟩
    have hv := visible (z := w) hb (fun i j h =>
      ⟨A (b, i, j), hw i j h _, Submodule.mem_span_singleton_self _⟩)
    rw [← Path.range_segment] at hv
    exact hv ⟨t, rfl⟩
  exact (leg false hx).symm.trans (leg true hy)

theorem path_connected (n : ℕ) (hd : 2 ≤ finrank ℝ E) :
    PathConnectedSpace (Ordered n E) :=
  isPathConnected_iff_pathConnectedSpace.mp (connected n hd)

/-- Every labelled configuration loop contracts in ambient dimension
at least three. The proof works for arbitrary continuous loops. -/
theorem simply_connected (n : ℕ) (hd : 3 ≤ finrank ℝ E) :
    SimplyConnectedSpace (Ordered n E) := by
  have h2 : 2 ≤ finrank ℝ E := by omega
  apply PolygonalLoops.simply_connected (open_configurations n E) (connected n h2)
  intro N v
  let A := fun k : Fin N × Fin N × Fin n × Fin n =>
    Submodule.span ℝ {v k.1 k.2.2.1 - v k.1 k.2.2.2, v k.2.1 k.2.2.1 - v k.2.1 k.2.2.2}
  obtain ⟨z, hz, h⟩ := avoid (n := n) h2 A (fun _ => plane_proper hd _ _)
  refine ⟨z, hz, ?_⟩
  rintro i j _ ⟨a, b, _, _, _, rfl⟩ hy
  refine visible hy (fun k l hkl => ⟨A (i,j,k,l), h k l hkl _, ?_⟩)
  have h₁ : v i k - v i l ∈ A (i,j,k,l) := Submodule.subset_span (by simp)
  have h₂ : v j k - v j l ∈ A (i,j,k,l) := Submodule.subset_span (by simp)
  have hab := (A (i,j,k,l)).add_mem ((A _).smul_mem a h₁) ((A _).smul_mem b h₂)
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact hab

/-- In the plane the endpoint map onto permutations is surjective.
It does not yet identify the classes with the same permutation. -/
theorem planar_permutations (x : Ordered n (EuclideanSpace ℝ (Fin 2))) :
    Function.Surjective (labels x) := by
  let _ := path_connected n (E := EuclideanSpace ℝ (Fin 2)) (by simp)
  exact labels_surjective x

/-- Fundamental group of n indistinguishable particles in three-space. -/
def three_space (x : Ordered n (EuclideanSpace ℝ (Fin 3))) :
    FundamentalGroup (Unordered n (EuclideanSpace ℝ (Fin 3))) (forget x) ≃* Equiv.Perm (Fin n) := by
  let _ := simply_connected n (E := EuclideanSpace ℝ (Fin 3)) (by simp)
  exact permutationEquiv x

open ExchangePhases

/-- Every one-dimensional unitary representation of the actual
three-dimensional configuration group is trivial or the exchange sign. -/
theorem three_space_phases (x : Ordered n (EuclideanSpace ℝ (Fin 3)))
    (χ : FundamentalGroup (Unordered n (EuclideanSpace ℝ (Fin 3))) (forget x) →* Circle)
    {i j : Fin n} (h : i ≠ j) :
    χ = 1 ∨ χ = (parity (Fin n)).comp (three_space x).toMonoidHom := by
  let e := three_space x
  rcases permutation_characters (χ.comp e.symm.toMonoidHom) h with eq|eq
  · left
    apply MonoidHom.ext
    intro a
    simpa using DFunLike.congr_fun eq (e a)
  · right
    apply MonoidHom.ext
    intro a
    simpa [e] using DFunLike.congr_fun eq (e a)

end
end FromAxioms.SpatialExchange
