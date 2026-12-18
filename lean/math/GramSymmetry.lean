import math.UnitaryContinuity

/-!
# Unitary realization of a symmetry of a Gram matrix

Preserving a family of pairings determines the action on the closed
span. Adjoin the orthogonal complement as extra fixed vectors to get
a unique unitary representation on the entire ambient space, without
assuming the original family is total.
-/
namespace Theory.GramSymmetry
noncomputable section
open CyclicIsometry
open scoped InnerProductSpace

variable {G H I : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {a : I → H}

abbrev Orthogonal (a : I → H) := {x : H // ∀ i, ⟪a i,x⟫_ℂ = 0}

def augmented (a : I → H) : (I ⊕ Orthogonal a) → H := Sum.elim a Subtype.val

theorem total (a : I → H) : Total (augmented a) := by
  intro x h
  have hx : ∀ i, ⟪a i,x⟫_ℂ = 0 := fun i => h (.inl i)
  exact inner_self_eq_zero.mp (h (.inr ⟨x,hx⟩))

def Implements (a : I → H) (r : G → I → I) (D : G →* (H ≃ₗᵢ[ℂ] H)) :=
  (∀ g i, D g (a i) = a (r g i)) ∧ ∀ g (x : Orthogonal a), D g x = x

variable [CompleteSpace H]

theorem extend_total (h : Total a) (r : G → I → I)
    (unit : ∀ i, r 1 i = i) (mul : ∀ g k i, r (g*k) i = r g (r k i))
    (gram : ∀ g i j, ⟪a i,a j⟫_ℂ = ⟪a (r g i),a (r g j)⟫_ℂ) :
    ∃ D : G →* (H ≃ₗᵢ[ℂ] H), ∀ g i, D g (a i) = a (r g i) := by
  choose f hf using fun g => extension a (fun i => a (r g i)) h (gram g)
  have mult (g k : G) : f (g*k) = (f g).comp (f k) := by
    ext x
    apply determine h
    intro i
    change f (g*k) (a i) = f g (f k (a i))
    rw [hf,hf,hf,mul]
  have one : f 1 = LinearIsometry.id := by
    ext x
    apply determine h
    intro i
    rw [hf,unit]
    rfl
  have sur (g : G) : Function.Surjective (f g) := by
    intro y
    refine ⟨f g⁻¹ y,?_⟩
    change ((f g).comp (f g⁻¹)) y = y
    rw [← mult,mul_inv_cancel,one]
    rfl
  exact ⟨{
    toFun g := LinearIsometryEquiv.ofSurjective (f g) (sur g)
    map_one' := LinearIsometryEquiv.ext fun x => congrArg (fun T : H →ₗᵢ[ℂ] H => T x) one
    map_mul' g k := LinearIsometryEquiv.ext fun x =>
      congrArg (fun T : H →ₗᵢ[ℂ] H => T x) (mult g k) },hf⟩

theorem extend (a : I → H) (r : G → I → I)
    (unit : ∀ i, r 1 i = i) (mul : ∀ g k i, r (g*k) i = r g (r k i))
    (gram : ∀ g i j, ⟪a i,a j⟫_ℂ = ⟪a (r g i),a (r g j)⟫_ℂ) :
    ∃! D : G →* (H ≃ₗᵢ[ℂ] H), Implements a r D := by
  let R (g : G) : I ⊕ Orthogonal a → I ⊕ Orthogonal a := Sum.map (r g) id
  have u : ∀ i, R 1 i = i := by rintro (i|x) <;> simp [R,unit]
  have m : ∀ g k i, R (g*k) i = R g (R k i) := by
    rintro g k (i|x) <;> simp [R,mul]
  have e : ∀ g i j, ⟪augmented a i,augmented a j⟫_ℂ =
      ⟪augmented a (R g i),augmented a (R g j)⟫_ℂ := by
    rintro g (i|x) (j|y)
    · exact gram g i j
    · exact (y.property i).trans (y.property (r g i)).symm
    · rw [← inner_conj_symm,← inner_conj_symm (augmented a (R g (Sum.inr x)))]
      exact congrArg (starRingEnd ℂ) ((x.property j).trans (x.property (r g j)).symm)
    · rfl
  obtain ⟨D,hD⟩ := extend_total (total a) R u m e
  refine ⟨D,⟨fun g i => hD g (.inl i),fun g x => hD g (.inr x)⟩,?_⟩
  intro U hU
  apply MonoidHom.ext
  intro g
  apply LinearIsometryEquiv.ext
  intro x
  apply determine (total a) (A := (U g).toLinearIsometry) (B := (D g).toLinearIsometry)
  rintro (i|y)
  · exact (hU.1 g i).trans (hD g (.inl i)).symm
  · exact (hU.2 g y).trans (hD g (.inr y)).symm

theorem Implements.strong {r : G → I → I} {D : G →* (H ≃ₗᵢ[ℂ] H)}
    (h : Implements a r D) {X : Type*} [TopologicalSpace X] {f : X → G}
    (c : ∀ i, Continuous (fun x => a (r (f x) i))) : Strong (fun x => D (f x)) := by
  apply strong_of_total (total a)
  rintro (i|y)
  · change Continuous (fun x => D (f x) (a i))
    simp_rw [h.1]
    exact c i
  · change Continuous (fun x => D (f x) y)
    simp_rw [h.2]
    exact continuous_const

end
end Theory.GramSymmetry
