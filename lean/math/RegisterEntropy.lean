import math.ConditionalInformation
import math.Entanglement

/-!
# Entropy of a set of quantum registers

Each register has its own finite basis. A block can use any ordering of
its tensor factors. Two indexings describe the same subsystem when they
identify precisely the same basis configurations.
-/

namespace Theory.RegisterEntropy
open Matrix Composite Shannon StrongSubadditivity Entanglement
open scoped ComplexOrder
noncomputable section

variable {ι : Type} {D : ι → Type} {A B C F : Type}

abbrev Config (D : ι → Type) := (i : ι) → D i
abbrev Part (D : ι → Type) (s : Finset ι) := (i : s) → D i

/-- Coordinates for the tensor factors in `s`. -/
structure Block (D : ι → Type) (s : Finset ι) (A : Type) where
  read : Config D → A
  onto : Function.Surjective read
  agree : ∀ x y, read x = read y ↔ ∀ i ∈ s, x i = y i

namespace Block
variable {s t u : Finset ι}

def select (D : ι → Type) [∀ i, Nonempty (D i)] (s : Finset ι) :
    Block D s (Part D s) where
  read x i := x i
  onto a := by
    classical
    exact ⟨fun i => if h : i ∈ s then a ⟨i,h⟩ else Classical.arbitrary (D i),
      funext fun i => dite_eq_left i.property⟩
  agree x y := ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.property⟩

/-- Disjoint blocks admit independent assignments. -/
def pair [DecidableEq ι] (a : Block D s A) (b : Block D t B)
    (sep : Disjoint s t) (cover : s ∪ t = u) : Block D u (A × B) where
  read x := (a.read x,b.read x)
  onto := by
    rintro ⟨i,j⟩
    obtain ⟨x,rfl⟩ := a.onto i
    obtain ⟨y,rfl⟩ := b.onto j
    refine ⟨fun k => if k ∈ s then x k else y k, Prod.ext ?_ ?_⟩
    · exact (a.agree _ _).mpr fun k hk => ite_eq_left hk
    · exact (b.agree _ _).mpr fun k hk => ite_eq_right (Finset.disjoint_left.mp sep.symm hk)
  agree x y := by
    rw [Prod.mk.injEq, a.agree, b.agree, ← cover]
    simp only [Finset.mem_union, or_imp, forall_and]

variable [Fintype ι] [DecidableEq ι]

/-- A partition of all labels gives a change of basis indices. -/
def split (a : Block D s A) (b : Block D t B) (sep : Disjoint s t)
    (cover : s ∪ t = Finset.univ) : Config D ≃ A × B :=
  let p := a.pair b sep cover
  Equiv.ofBijective p.read ⟨fun _ _ h => funext fun i =>
    (p.agree _ _).mp h i (Finset.mem_univ i), p.onto⟩

@[simp] theorem split_apply (a : Block D s A) (b : Block D t B) (sep : Disjoint s t)
    (cover : s ∪ t = Finset.univ) (x : Config D) :
    a.split b sep cover x = (a.read x,b.read x) := rfl

/-- Any two encodings of the same registers differ by a bijection. -/
def changeIndex (a : Block D s A) (b : Block D s B) : A ≃ B where
  toFun x := b.read (Function.surjInv a.onto x)
  invFun x := a.read (Function.surjInv b.onto x)
  left_inv := by
    intro x
    dsimp
    exact ((a.agree _ _).mpr ((b.agree _ _).mp (Function.surjInv_eq _ _))).trans
      (Function.surjInv_eq a.onto x)
  right_inv := by
    intro x
    dsimp
    exact ((b.agree _ _).mpr ((a.agree _ _).mp (Function.surjInv_eq _ _))).trans
      (Function.surjInv_eq b.onto x)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem changeIndex_read (a : Block D s A) (b : Block D s B) (x : Config D) :
    a.changeIndex b (a.read x) = b.read x :=
  (b.agree _ _).mpr ((a.agree _ _).mp (Function.surjInv_eq a.onto _))

end Block

variable {X : Type}
abbrev State (X : Type) := Matrix X X ℂ

/-- Group the indices and trace out the second block. -/
def reduced [Fintype B] (ρ : State X) (e : X ≃ A × B) : State A :=
  ptraceB (ρ.submatrix e.symm e.symm)

theorem reduced_positive [Fintype A] [Fintype B] [DecidableEq B] {ρ : State X} (hp : ρ.PosSemidef) (e : X ≃ A × B) :
    (reduced ρ e).PosSemidef :=
  ptraceB_posSemidef (hp.submatrix e.symm)

theorem reduced_change [Fintype B] [Fintype F]
    (ρ : State X) (e : X ≃ A × B) (g : X ≃ C × F) (p : A ≃ C) (q : B ≃ F)
    (comm : ∀ x, (p (e x).1,q (e x).2) = g x) :
    reduced ρ g = Matrix.reindex p p (reduced ρ e) := by
  have h (x : C) (y : B) : g.symm (x,q y) = e.symm (p.symm x,y) := by
    apply g.injective
    rw [g.apply_symm_apply, ← comm, e.apply_symm_apply, p.apply_symm_apply]
  ext i j
  simp only [reduced, Matrix.reindex_apply, submatrix_apply, ptraceB_apply]
  rw [← q.sum_comp]
  simp only [h]

theorem reindex_entropy [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (k : ℝ) {ρ : State A} (hp : ρ.PosSemidef) (e : A ≃ B) :
    vonNeumann k (Matrix.reindex e e ρ) = vonNeumann k ρ := by
  have h : (Matrix.reindex e e ρ).PosSemidef := hp.submatrix _
  rw [entropy_from_spectrum k h, entropy_from_spectrum k hp]
  simp only [nonzeroSpectrum, charpoly_reindex]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  [∀ i, DecidableEq (D i)]

open Block

def partition (D : ι → Type) [∀ i, Nonempty (D i)] (s : Finset ι) :
    Config D ≃ Part D s × Part D sᶜ :=
  (select D s).split (select D sᶜ) disjoint_compl_right sup_compl_eq_top

/-- The complete entropy profile, using the same state for every subset. -/
def profile (k : ℝ) (ρ : State (Config D)) (s : Finset ι) : ℝ :=
  vonNeumann k (reduced ρ (partition D s))

variable {s t : Finset ι} {ρ : State (Config D)}

/-- Reordering or regrouping a bipartition does not change its entropy. -/
theorem profile_eq [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (k : ℝ) (hp : ρ.PosSemidef) (a : Block D s A) (b : Block D t B)
    (sep : Disjoint s t) (cover : s ∪ t = Finset.univ) :
    profile k ρ s = vonNeumann k (reduced ρ (a.split b sep cover)) := by
  have et : t = sᶜ := by
    ext i
    rw [Finset.mem_compl]
    have hc : i ∈ s ∪ t := cover.symm ▸ Finset.mem_univ i
    exact ⟨fun h => Finset.disjoint_left.mp sep.symm h, (Finset.mem_union.mp hc).resolve_left⟩
  subst t
  unfold profile
  rw [reduced_change ρ (partition D s) _ ((select D s).changeIndex a)
    ((select D sᶜ).changeIndex b) (by intro x; simp [partition])]
  exact (reindex_entropy k (reduced_positive hp _) _).symm


/-- Use a concrete inverse to the block coordinates without needing to
supply an explicit permutation of the whole product basis. -/
theorem profile_at [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (k : ℝ) (hp : ρ.PosSemidef) (a : Block D s A) (b : Block D t B)
    (sep : Disjoint s t) (cover : s ∪ t = Finset.univ) (f : A × B → Config D)
    (inv : ∀ x, f (a.read x,b.read x) = x) :
    profile k ρ s = vonNeumann k (ptraceB (ρ.submatrix f f)) := by
  have eq : f = (a.split b sep cover).symm := by
    funext y
    obtain ⟨x,rfl⟩ := (a.split b sep cover).surjective y
    rw [Equiv.symm_apply_apply]
    exact inv x
  rw [eq]
  exact profile_eq k hp a b sep cover

/-- Complementary subsystems of a pure state have equal entropy, with no
restriction on local dimensions or on the number of parties. -/
theorem pure_complement (k : ℝ) (ψ : Config D → ℂ) (s : Finset ι) :
    profile k (Universal.ketbra ψ ψ) s = profile k (Universal.ketbra ψ ψ) sᶜ := by
  let e := partition D s
  have hp := Universal.ketbra_posSemidef ψ
  rw [profile_at k hp (select D sᶜ) (select D s) disjoint_compl_left
    compl_sup_eq_top (fun p => e.symm p.swap)
    (by intro x; exact e.symm_apply_apply x)]
  let φ := ψ ∘ e.symm
  have h : ptraceB ((Universal.ketbra ψ ψ).submatrix
      (fun p : Part D sᶜ × Part D s => e.symm p.swap) (fun p => e.symm p.swap)) =
      ptraceA (Universal.ketbra φ φ) := by
    ext i j
    simp only [ptraceB_apply, ptraceA_apply, submatrix_apply, Universal.ketbra_apply,
      Prod.swap_prod_mk, φ, Function.comp_apply]
  rw [h]
  exact pure_reduced_entropy k φ

end
end Theory.RegisterEntropy
