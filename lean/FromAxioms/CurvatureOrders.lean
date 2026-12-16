import FromAxioms.EulerDensity

/-!
# Index orders in curvature contractions

There are three ways to pair four slots. Antisymmetry within a
pair and exchange of pairs account for all 24 orders, with signs.
-/
namespace FromAxioms.CurvatureOrders
noncomputable section
open Matrix Curvature FirstOrderAction CharacteristicForm EulerContractions
abbrev J := Fin 4
variable {A : Type*} [CommRing A]

structure Riemann (R : Tensor A) : Prop where
  first : ∀ i j k l, R i j k l = -R j i k l
  second : ∀ i j k l, R i j k l = -R i j l k
  exchange : ∀ i j k l, R i j k l = R k l i j
  cyclic : ∀ i j k l, R i j k l + R i l j k = R i k j l

inductive Pattern | direct | across | twist

def view (R : Tensor A) : Pattern → Tensor A
  | .direct => R
  | .across => fun i j => Matrix.of fun k l => R i k j l
  | .twist => fun i j => Matrix.of fun k l => R i l j k

def ordered (R : Tensor A) (a b c d : J) : Tensor A :=
  fun i j => Matrix.of fun k l =>
    let v : J → J := ![i,j,k,l]
    R (v a) (v b) (v c) (v d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4000 in
private theorem orders : ∀ a b c d : J,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
    (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 2) ∨
    (a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 3) ∨
    (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2) ∨
    (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1) ∨
    (a = 2 ∧ b = 3 ∧ c = 1 ∧ d = 0) ∨
    (a = 3 ∧ b = 2 ∧ c = 0 ∧ d = 1) ∨
    (a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∨
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 1) ∨
    (a = 2 ∧ b = 0 ∧ c = 1 ∧ d = 3) ∨
    (a = 2 ∧ b = 0 ∧ c = 3 ∧ d = 1) ∨
    (a = 1 ∧ b = 3 ∧ c = 0 ∧ d = 2) ∨
    (a = 1 ∧ b = 3 ∧ c = 2 ∧ d = 0) ∨
    (a = 3 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2 ∧ d = 0) ∨
    (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 2) ∨
    (a = 0 ∧ b = 3 ∧ c = 2 ∧ d = 1) ∨
    (a = 3 ∧ b = 0 ∧ c = 1 ∧ d = 2) ∨
    (a = 3 ∧ b = 0 ∧ c = 2 ∧ d = 1) ∨
    (a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 3) ∨
    (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 0) ∨
    (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 3) ∨
    (a = 2 ∧ b = 1 ∧ c = 3 ∧ d = 0) := by decide +kernel

theorem reduce {R : Tensor A} (h : Riemann R) (a b c d : J)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ s : Pattern, ∃ u : A, (u = 1 ∨ u = -1) ∧ ∀ i j k l, ordered R a b c d i j k l = u * view R s i j k l := by
  rcases orders a b c d ab ac ad bc bd cd with
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨.direct,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view]
  · refine ⟨.direct,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.second i j l k]
  · refine ⟨.direct,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first j i k l]
  · refine ⟨.direct,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first j i l k,h.second i j l k]
  · refine ⟨.direct,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.exchange k l i j]
  · refine ⟨.direct,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.second k l j i,h.exchange k l i j]
  · refine ⟨.direct,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first l k i j,h.exchange k l i j]
  · refine ⟨.direct,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first l k j i,h.second k l j i,h.exchange k l i j]
  · refine ⟨.across,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view]
  · refine ⟨.across,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.second i k l j]
  · refine ⟨.across,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first k i j l]
  · refine ⟨.across,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first k i l j,h.second i k l j]
  · refine ⟨.across,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.exchange j l i k]
  · refine ⟨.across,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.second j l k i,h.exchange j l i k]
  · refine ⟨.across,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first l j i k,h.exchange j l i k]
  · refine ⟨.across,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first l j k i,h.second j l k i,h.exchange j l i k]
  · refine ⟨.twist,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view]
  · refine ⟨.twist,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.second i l k j]
  · refine ⟨.twist,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first l i j k]
  · refine ⟨.twist,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first l i k j,h.second i l k j]
  · refine ⟨.twist,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.exchange j k i l]
  · refine ⟨.twist,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.second j k l i,h.exchange j k i l]
  · refine ⟨.twist,-1,.inr rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first k j i l,h.exchange j k i l]
  · refine ⟨.twist,1,.inl rfl,?_⟩
    intro i j k l
    simp [ordered,view,
      h.first k j l i,h.second j k l i,h.exchange j k i l]

def permute (R : Tensor A) (σ : Equiv.Perm J) := ordered R (σ 0) (σ 1) (σ 2) (σ 3)

theorem order {R : Tensor A} (h : Riemann R) (σ : Equiv.Perm J) :
    ∃ s : Pattern, ∃ u : A, (u = 1 ∨ u = -1) ∧ ∀ i j k l, permute R σ i j k l = u * view R s i j k l := by
  apply reduce h <;> exact σ.injective.ne (by decide)

variable [Algebra ℝ A]
  (δ : J → Derivation ℝ A A) (Γ : Conn 4 A) (g : Block A)

def lower : Tensor A := fun i j => Matrix.of fun k l => (g * curvature δ Γ k l) i j

theorem symmetries (hd : Commuting δ) (ht : TorsionFree Γ) (hg : gᵀ = g)
    (hc : Compatible δ Γ g) : Riemann (lower δ Γ g) := by
  have hr (i j k l : J) : lower δ Γ g i j k l = -lower δ Γ g i j l k := by
    simp only [lower,Matrix.of_apply]
    rw [curvature_antisymm δ Γ k l,
      Matrix.mul_neg,Matrix.neg_apply]
  refine ⟨fun i j k l => ?_,hr,lowered_curvature_pair_symm δ Γ g hd ht hg hc,?_⟩
  · exact congrFun (congrFun (lowered_curvature_antisymm δ Γ g hd hg hc k l) j) i
  · intro i j k l
    have h := lowered_first_bianchi δ Γ g ht i j k l
    change lower δ Γ g i j k l + lower δ Γ g i k l j + lower δ Γ g i l j k = 0 at h
    rw [hr i k l j] at h
    linear_combination h

end
end FromAxioms.CurvatureOrders
