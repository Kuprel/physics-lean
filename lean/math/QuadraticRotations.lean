import math.QuadraticIteration
import math.WordGraphs

/-!
# Unitary exponentials of the finite bilocal fields

Every finite Hermitian combination has its own strongly continuous
unitary group. A unitary matching the preparations intertwines all
of these groups at once.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators CyclicIsometry HamiltonianDictionary Stone
open scoped InnerProductSpace

variable {H I K E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x : I → H} {t : ℂ} {f : Prep I → K} {g : Prep I → E}

structure Model (t : ℂ) (x : I → H) (f : Prep I → K) : Prop where
  contraction : ‖t‖ ≤ 1
  realizes : Realizes t x f
  total : Total f

structure Smear (I : Type) where
  n : ℕ
  legs : Fin n → Fin 2 → I
  amplitude : Fin n → ℂ

def single (z : Fin 2 → I) (a : ℂ) : Smear I := ⟨1,fun _ => z,fun _ => a⟩

variable [CompleteSpace K] [CompleteSpace E]
  (m : Model t x f) (b : Model t x g)

include m in
theorem Model.essential (j : Smear I) :
    IsSelfAdjoint (field j.legs j.amplitude t x f).closure :=
  self_adjoint _ _ m.total m.realizes m.contraction

def Model.rotation (j : Smear I) : Stone.Flow K := StoneConverse.evolutionOf (m.essential j)

theorem Model.generator (j : Smear I) :
    Stone.generator (m.rotation j) = (field j.legs j.amplitude t x f).closure :=
  StoneConverse.generates _

include m in
theorem Model.unique (j : Smear I) :
    ∃! F : Stone.Flow K, Stone.generator F = (field j.legs j.amplitude t x f).closure :=
  (StoneConverse.stone_iff _).mp (m.essential j)

theorem Model.rate (j : Smear I) (p : Prep I) :
    HasDerivAt (fun r => (m.rotation j).U r (f p))
      (-Complex.I • insertions j.legs j.amplitude t x f p) 0 := by
  have a : (f p,insertions j.legs j.amplitude t x f p) ∈ (Stone.generator (m.rotation j)).graph := by
    rw [m.generator]
    apply LinearPMap.le_graph_of_le (LinearPMap.le_closure _)
    rw [field,graph m.total (pair _ _ m.realizes)]
    exact label _ _ _
  obtain ⟨u,h,k⟩ := (Stone.generator (m.rotation j)).mem_graph_iff.mp a
  change u.val = f p at h
  change Stone.generator (m.rotation j) u = insertions j.legs j.amplitude t x f p at k
  rw [← h,← k]
  exact Stone.at_zero _ _

theorem Model.differentiate (z : Fin 2 → I) (a : ℂ) (p : Prep I) :
    HasDerivAt (fun r => (m.rotation (single z a)).U r (f p))
      (-Complex.I • (a • create z f p + starRingEnd ℂ a • annihilate t x z f p)) 0 := by
  have h := m.rate (single z a) p
  have r : insertions (single z a).legs (single z a).amplitude t x f p =
      a • create z f p + starRingEnd ℂ a • annihilate t x z f p := by
    change (∑ _ : Fin 1, (a • create z f p + starRingEnd ℂ a • annihilate t x z f p)) = _
    rw [Fintype.sum_unique]
  rwa [r] at h

theorem Model.conjugate {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p)
    (j : Smear I) (r : ℝ) (y : K) :
    T ((m.rotation j).U r y) = (b.rotation j).U r (T y) := by
  have u := pair j.legs j.amplitude m.realizes
  have v := pair j.legs j.amplitude b.realizes
  have l := WordOperators.transport m.total b.total u v e
    (map j.legs j.amplitude T.toLinearEquiv.toLinearMap e t x)
  have h : Conjugates (Stone.generator (m.rotation j)) (Stone.generator (b.rotation j)) T := by
    rw [m.generator,b.generator]
    exact closures l (closable m.total u) (closable b.total v)
  exact iff_generator.mpr h r y

end
end Theory.QuadraticWords
