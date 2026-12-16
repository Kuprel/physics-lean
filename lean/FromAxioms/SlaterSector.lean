import FromAxioms.OrbitalFilling

/-!
# Slater expansion of the antisymmetric tensor sector

Work in the tensor-product coordinates of a one-body Hilbert basis.
The label type can be infinite. Its order chooses the orientation of
each determinant and need not be the energy order. The squared norm
sums over all ordered tuples, including coinciding indices.
-/
namespace FromAxioms.SlaterSector
open Equiv Matrix
noncomputable section
variable {ι : Type*} [LinearOrder ι] {n : ℕ}

abbrev Tuple (ι : Type*) (n : ℕ) := Fin n → ι
abbrev Config (ι : Type*) (n : ℕ) := {s : Finset ι // s.card = n}
def sorted (s : Config ι n) : Tuple ι n := s.val.orderEmbOfFin s.property
def label (p : Config ι n × Perm (Fin n)) := sorted p.1 ∘ p.2
def sign (σ : Perm (Fin n)) : ℂ := ((σ.sign : ℤ) : ℂ)
def Anti (ψ : Tuple ι n → ℂ) :=
  ∀ (q : Tuple ι n) (σ : Perm (Fin n)), ψ (q ∘ σ) = sign σ * ψ q

theorem sorted_range (s : Config ι n) : Set.range (sorted s) = ↑s.val :=
  Finset.range_orderEmbOfFin _ _

theorem label_range (s : Config ι n) (σ : Perm (Fin n)) :
    Set.range (label (s,σ)) = ↑s.val := by
  rw [label, Set.range_comp, σ.surjective.range_eq, Set.image_univ, sorted_range]

theorem distinct : Function.Injective (label (ι := ι) (n := n)) := by
  rintro ⟨s,σ⟩ ⟨t,τ⟩ h
  have he : s = t := Subtype.ext (Finset.coe_injective
    ((label_range s σ).symm.trans ((congrArg Set.range h).trans (label_range t τ))))
  subst t
  have eq : σ = τ := Equiv.ext fun i =>
    (s.val.orderEmbOfFin s.property).injective (congrFun h i)
  rw [eq]

theorem enumerate {q : Tuple ι n} (hq : Function.Injective q) : q ∈ Set.range label := by
  let s : Config ι n := ⟨Finset.univ.image q, by
    rw [Finset.card_image_of_injective _ hq,Finset.card_univ,Fintype.card_fin]⟩
  have hr : Set.range (sorted s) = Set.range q := by
    rw [sorted_range]
    simp [s]
  have h (i) : q i ∈ Set.range (sorted s) := by rw [hr]; exact Set.mem_range_self i
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j hij
    apply hq
    rw [← hf, ← hf,hij]
  exact ⟨(s,Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩),funext hf⟩

omit [LinearOrder ι] in
theorem pauli {ψ : Tuple ι n → ℂ} (h : Anti ψ) {q : Tuple ι n} (hq : ¬ Function.Injective q) :
    ψ q = 0 := by
  unfold Function.Injective at hq
  push Not at hq
  obtain ⟨i,j,e,hij⟩ := hq
  have hs : q ∘ Equiv.swap i j = q := by
    funext k
    by_cases a : k = i
    · simp [a,e]
    by_cases b : k = j
    · simp [b,e]
    simp [Equiv.swap_apply_of_ne_of_ne a b]
  have he := h q (Equiv.swap i j)
  simp only [hs,sign,Perm.sign_swap hij] at he
  norm_num at he
  linear_combination he / 2

def root (n : ℕ) : ℂ := (Real.sqrt n.factorial : ℝ)
def det (s : Config ι n) (q : Tuple ι n) : ℂ :=
  (Matrix.of fun i j => if q i = sorted s j then (1:ℂ) else 0).det
def slater (s : Config ι n) (q : Tuple ι n) : ℂ := det s q / root n
def coeff (ψ : Tuple ι n → ℂ) (s : Config ι n) := root n * ψ (sorted s)

theorem root_ne (n : ℕ) : root n ≠ 0 := by
  have h := Nat.factorial_pos n
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast h)).ne'

theorem alternating (s : Config ι n) : Anti (slater s) := by
  intro q σ
  have e : det s (q ∘ σ) = sign σ * det s q :=
    Matrix.det_permute σ (Matrix.of fun i j => if q i = sorted s j then (1:ℂ) else 0)
  rw [slater,slater,e,mul_div_assoc]

theorem coordinates (s t : Config ι n) :
    det s (sorted t) = if s = t then 1 else 0 := by
  split
  next h =>
    subst t
    have he : (Matrix.of fun i j => if sorted s i = sorted s j then (1:ℂ) else 0) = 1 := by
      ext i j
      simp [sorted,Matrix.one_apply]
    rw [det,he,Matrix.det_one]
  next h =>
    have hn : ¬t.val ⊆ s.val :=
      fun hs => h (Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (by rw [s.property,t.property])).symm)
    obtain ⟨a,hat,has⟩ := Finset.not_subset.mp hn
    obtain ⟨i,hi⟩ := (sorted_range t).symm ▸ (show a ∈ (↑t.val : Set ι) from hat)
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have e : sorted t i ≠ sorted s j := by
      rw [hi]
      intro ha
      exact has (ha.symm ▸ (show sorted s j ∈ s.val from by
        change sorted s j ∈ (↑s.val : Set ι)
        rw [← sorted_range]
        exact Set.mem_range_self j))
    exact if_neg e

theorem coefficient (s t : Config ι n) : coeff (slater s) t = if s = t then 1 else 0 := by
  rw [coeff,slater,coordinates,mul_div_cancel₀ _ (root_ne n)]

theorem complete {ψ : Tuple ι n → ℂ} (h : Anti ψ) (q : Tuple ι n) :
    HasSum (fun s => coeff ψ s * slater s q) (ψ q) := by
  by_cases hq : Function.Injective q
  · obtain ⟨⟨t,σ⟩,rfl⟩ := enumerate hq
    refine (hasSum_ite_eq t (ψ (label (t,σ)))).congr_fun fun s => ?_
    rw [label, alternating s, h, coeff, slater, coordinates]
    split
    next e => subst s; field_simp [root_ne]
    next => ring
  · rw [pauli h hq]
    simp only [fun s => pauli (alternating s) hq,mul_zero]
    exact hasSum_zero

end
end FromAxioms.SlaterSector
