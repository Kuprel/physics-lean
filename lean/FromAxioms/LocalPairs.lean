import FromAxioms.SpacetimeFields
import FromAxioms.PremiseLinks

/-!
# Statistics from no signalling for local tests on two copies

Use the even observables formed by pairing one field from each of two
independent copies. The individual fields need not be observables.
The local operations and tests must generate these pairs in matrix
elements. No boundedness of the resulting fields is required.

Two laboratory assumptions enter in addition to no signalling. The lab
must have access to those even pairs, including the required components,
and a separated pair of compact smearings can be translated far away.
We do not assume a commutation law for the fields or an exchange phase.
-/
namespace FromAxioms.LocalPairs
open Filter Topology TensorProduct InteractingStatistics SpectralFields PremiseLinks
noncomputable section

section Approximation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Complex linear combinations of available operations approximate the
given operator on the common domain, in weak matrix elements. -/
def generates (S : Set (Module.End ℂ E)) (A : Module.End ℂ E) :=
  ∃ a : ℕ → Module.End ℂ E, (∀ k, a k ∈ Submodule.span ℂ S) ∧
    ∀ u v, Tendsto (fun k => inner ℂ u (a k v)) atTop (𝓝 (inner ℂ u (A v)))

theorem extend {S : Set (Module.End ℂ E)} {A B C : Module.End ℂ E}
    (ha : generates S A) (hb : ∀ u v, inner ℂ u (B v) = inner ℂ (C u) v)
    (h : ∀ U ∈ S, U * B = B * U) : A * B = B * A := by
  obtain ⟨a,mem,lim⟩ := ha
  have span (U : Module.End ℂ E) (hu : U ∈ Submodule.span ℂ S) : U * B = B * U := by
    induction hu using Submodule.span_induction with
    | mem X hX => exact h X hX
    | zero => rw [zero_mul,mul_zero]
    | add X Y _ _ hx hy => rw [add_mul,mul_add,hx,hy]
    | smul c X _ hx => rw [smul_mul_assoc,mul_smul_comm,hx]
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [Module.End.mul_apply,Module.End.mul_apply,hb]
  apply tendsto_nhds_unique (lim u (B v))
  apply (lim (C u) v).congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [← hb,← Module.End.mul_apply,← span _ (mem k),Module.End.mul_apply]

/-- Extend causal locality first through the tests, then through the operations.
Only the remote limiting operator needs a domain adjoint. -/
theorem remote (ops : Set (E ≃ₗ[ℂ] E)) (tests : Set (Module.End ℂ E))
    (unitary : ∀ U ∈ ops, ∀ u v, inner ℂ (U u) (U v) = inner ℂ u v)
    (s2 : ∀ U ∈ ops, ∀ P ∈ tests, NoSignal U P)
    {A B C : Module.End ℂ E}
    (hop : generates ((fun U : E ≃ₗ[ℂ] E => U.toLinearMap) '' ops) A)
    (ht : generates tests B) (hb : ∀ u v, inner ℂ u (B v) = inner ℂ (C u) v) :
    A * B = B * A := by
  apply extend hop hb
  rintro _ ⟨U,hU,rfl⟩
  symm
  apply extend (C := U.symm.toLinearMap) ht
  · intro u v
    simpa using unitary U hU (U.symm u) v
  · exact fun P hp => commute_of_noSignal U P (unitary U hU) (s2 U hU P hp)

end Approximation

variable {ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (φ : InteractingStatistics.Field ι F H n)

def pair (i j : ι) (f g : F) : Module.End ℂ (H ⊗[ℂ] H) :=
  TensorProduct.map (φ.X i f) (φ.X j g)

theorem adjoint (i j : ι) (f g : F) (u v : H ⊗[ℂ] H) :
    inner ℂ u (pair φ i j f g v) =
      inner ℂ (pair φ (φ.adj i) (φ.adj j) (φ.conj f) (φ.conj g) u) v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b x y => rw [map_add,inner_add_left,inner_add_left,x,y]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add c d x y => rw [map_add,inner_add_right,inner_add_right,x,y]
    | tmul c d => simp only [pair,map_tmul,inner_tmul,φ.adjoint]

/-- The operations and readouts in the union of the two indicated
supports. The two factors act on separate copies. -/
structure Lab where
  ops : F → F → Set ((H ⊗[ℂ] H) ≃ₗ[ℂ] (H ⊗[ℂ] H))
  tests : F → F → Set (Module.End ℂ (H ⊗[ℂ] H))
  isometry : ∀ f g, ∀ U ∈ ops f g, ∀ u v, inner ℂ (U u) (U v) = inner ℂ u v
  control : ∀ i j f g, generates ((fun U => LinearEquiv.toLinearMap U) '' ops f g)
    (pair φ i j f g)
  readout : ∀ i j f g, generates (tests f g) (pair φ i j f g)

variable (D : Lab φ)

def causal :=
  ∀ f a g b, φ.sep f g → φ.sep a b → φ.sep f b → φ.sep a g →
    ∀ U ∈ D.ops f a, ∀ P ∈ D.tests g b, NoSignal U P

theorem doubled (s2 : causal φ D) (i j k l : ι) (f g a b : F)
    (h : φ.sep f g) (h' : φ.sep a b) (hf : φ.sep f b) (hg : φ.sep a g) :
    TensorProduct.map (φ.X i f * φ.X j g) (φ.X k a * φ.X l b) =
      TensorProduct.map (φ.X j g * φ.X i f) (φ.X l b * φ.X k a) := by
  rw [TensorProduct.map_mul,TensorProduct.map_mul]
  exact remote _ _ (D.isometry f a) (s2 f a g b h h' hf hg)
    (D.control i k f a) (D.readout j l g b) (adjoint φ j l g b)

/-- A given separated pair can be moved away from any other such pair
by a common isometry intertwining the fields. -/
def movable :=
  ∀ f g a b, φ.sep f g → φ.sep a b →
    ∃ (c d : F) (T : Module.End ℂ H), φ.sep c d ∧ φ.sep f d ∧ φ.sep c g ∧
      (∀ u v, inner ℂ (T u) (T v) = inner ℂ u v) ∧
      (∀ k v, φ.X k c (T v) = T (φ.X k a v)) ∧
      (∀ l v, φ.X l d (T v) = T (φ.X l b v))

/-- The second copy supplies a common reference amplitude for every
pair in the first. The zero-product case needs no reference. -/
theorem exchange (move : movable φ) (s2 : causal φ D) :
    ∃ z, localAt φ.X φ.sep z := by
  by_cases hz : ∀ i j f g, φ.sep f g → φ.X i f * φ.X j g = 0
  · exact ⟨0,fun i j f g h => by rw [zero_smul,hz i j f g h]⟩
  push Not at hz
  obtain ⟨k,l,a,b,hab,ne⟩ := hz
  rw [Ne,LinearMap.ext_iff] at ne
  push Not at ne
  obtain ⟨v,hv⟩ := ne
  let w := φ.X k a (φ.X l b v)
  have hw : inner ℂ w w ≠ 0 := fun he => hv (inner_self_eq_zero.mp he)
  refine ⟨inner ℂ w (φ.X l b (φ.X k a v)) / inner ℂ w w, ?_⟩
  intro i j f g h
  obtain ⟨c,d,T,hcd,hfd,hcg,iso,ha,hb⟩ := move f g a b h hab
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have e := congrArg (fun A : Module.End ℂ (H ⊗[ℂ] H) =>
    inner ℂ (x ⊗ₜ[ℂ] T w) (A (y ⊗ₜ[ℂ] T v)))
    (doubled φ D s2 i j k l f g c d h hcd hfd hcg)
  simp only [map_tmul,inner_tmul,Module.End.mul_apply,hb,ha,iso] at e
  rw [LinearMap.smul_apply,inner_smul_right,div_mul_eq_mul_div,eq_div_iff hw,mul_comm
    (inner ℂ w (φ.X l b (φ.X k a v)))]
  exact e

/-- Integer displacements along one spatial axis suffice. The extent
can bound the sum of time and space radii about the origin. -/
structure Translations where
  shift : ℕ → F → F
  act : ℕ → Module.End ℂ H
  iso : ∀ r u v, inner ℂ (act r u) (act r v) = inner ℂ u v
  covariant : ∀ r i f v, φ.X i (shift r f) (act r v) = act r (φ.X i f v)
  preserves : ∀ r f g, φ.sep f g → φ.sep (shift r f) (shift r g)
  extent : F → ℝ
  apart : ∀ (r : ℕ) f g, extent f + extent g < (r : ℝ) → φ.sep f (shift r g)

theorem move_pair (T : Translations φ) : movable φ := by
  intro f g a b _ hab
  obtain ⟨r,hr⟩ := exists_nat_gt (max (T.extent f + T.extent b) (T.extent g + T.extent a))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  exact ⟨_,_,_,T.preserves r a b hab,T.apart r f b h₁,φ.symm _ _ (T.apart r g a h₂),
    T.iso r,fun k v => T.covariant r k a v,fun l v => T.covariant r l b v⟩

variable [AddCommGroup F] [Module ℂ F]

/-- Operator spin-statistics including interacting multiplets under
the two-copy lab and positive covariant vacuum assumptions. -/
theorem general_spin_statistics (T : Translations φ) (s2 : causal φ D) (L : LinearTests φ)
    (involution : ∀ i, φ.adj (φ.adj i) = i) (upper : ∀ i, φ.up (φ.adj i) = φ.up i)
    (lower : ∀ i, φ.down (φ.adj i) = φ.down i)
    (active : ∃ i v, φ.X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests φ i))
    (i j : ι) (f g : F) (sep : φ.sep f g) :
    (Even n → φ.X i f * φ.X j g = φ.X j g * φ.X i f) ∧
    (Odd n → φ.X i f * φ.X j g = -(φ.X j g * φ.X i f)) :=
  SpacetimeFields.general_spin_statistics φ L involution upper lower active
    (exchange φ D (move_pair φ T) s2) i j f g sep

end
end FromAxioms.LocalPairs
