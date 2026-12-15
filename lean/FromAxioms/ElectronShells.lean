import FromAxioms.Hydrogen
import FromAxioms.SpinStatistics
import FromAxioms.Exchange

/-!
# How many electrons fit in a shell?

Tensor the regular spatial orbitals with the two spin projections.
On the resulting finite basis an antisymmetric amplitude is possible
exactly up to the dimension, with a Slater determinant attaining the bound.
This is a capacity calculation for independent electrons.
-/
namespace FromAxioms.ElectronShells
open Hydrogen Exchange Spin Matrix Schrodinger3
noncomputable section

/-- The two coordinate vectors of the spin-half representation really
are the two eigenvectors of the spin projection. -/
theorem projections :
    Sx * Sx + Sy * Sy + Sz * Sz = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    ∀ i : Fin 2, Sz *ᵥ Pi.single i (1 : ℂ) =
      (if i = 0 then (1/2 : ℂ) else -(1/2)) • Pi.single i (1 : ℂ) := by
  refine ⟨spin_half_casimir,?_⟩
  intro i
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [Sz,σz,mulVec,dotProduct,Fin.sum_univ_two,Pi.single_apply]

abbrev Label (n : ℕ) := Orbital n × Fin 2

variable {m γ : ℝ} {n N : ℕ}

def spinWave (R : Shell m γ n) (a : Label n) (x : Space × Fin 2) : ℂ :=
  if a.2 = x.2 then wave R a.1 x.1 else 0

theorem independent (R : Shell m γ n) (hm : 0 < m) (hγ : 0 < γ) :
    LinearIndependent ℂ (spinWave R) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  apply Fintype.linearIndependent_iff.mp (Hydrogen.independent R hm hγ)
    (fun i => c (i,a.2)) _ a.1
  funext x
  have h := congrFun hc (x,a.2)
  rw [Fintype.sum_prod_type] at h
  rcases a with ⟨a,s⟩
  fin_cases s <;> simpa [Finset.sum_apply,spinWave] using h

theorem card_labels (n : ℕ) : Fintype.card (Label n) = 2*n^2 := by
  rw [Fintype.card_prod,card_orbitals,Fintype.card_fin,mul_comm]

theorem dimension (R : Shell m γ n) (hm : 0 < m) (hγ : 0 < γ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (spinWave R))) = 2*n^2 := by
  rw [finrank_span_eq_card (independent R hm hγ),card_labels]

variable {α : Type*}

def Fermionic (ψ : (Fin N → α) → ℂ) : Prop :=
  ∀ x i j, i ≠ j → ψ (x ∘ Equiv.swap i j) = -ψ x

theorem distinct {ψ : (Fin N → α) → ℂ} (h : Fermionic ψ) {x : Fin N → α}
    (hx : ψ x ≠ 0) : Function.Injective x := by
  intro i j he
  by_contra hij
  exact hx (pauli_exclusion_many ψ h x i j hij he)

/-- In the occupation basis, putting one electron in each selected
spin-orbital makes the Slater matrix the identity. -/
theorem attainable {x : Fin N → α} (h : Function.Injective x) :
    ∃ ψ, Fermionic ψ ∧ ψ x = 1 := by
  classical
  let φ := fun i y => if x i = y then (1 : ℂ) else 0
  refine ⟨slater φ,slater_antisymmetric φ,?_⟩
  have he : Matrix.of (fun i j => φ i (x j)) = 1 := by
    ext i j
    simp [φ,h.eq_iff,Matrix.one_apply]
  rw [slater,he,det_one]

theorem possible_iff (α : Type*) [Fintype α] (N : ℕ) :
    (∃ (ψ : (Fin N → α) → ℂ) (x : Fin N → α), Fermionic ψ ∧ ψ x ≠ 0) ↔
    N ≤ Fintype.card α := by
  constructor
  · rintro ⟨ψ,x,h,hx⟩
    simpa using Fintype.card_le_of_injective x (distinct h hx)
  · intro h
    let x : Fin N → α := fun i => (Fintype.equivFin α).symm (Fin.castLE h i)
    have hi : Function.Injective x :=
      (Fintype.equivFin α).symm.injective.comp
        (show Function.Injective (Fin.castLE h) from fun _ _ he => Fin.castLE_inj.mp he)
    obtain ⟨ψ,hψ,hx⟩ := attainable hi
    exact ⟨ψ,x,hψ,by rw [hx]; exact one_ne_zero⟩


theorem per_orbital {ψ : (Fin N → Label n) → ℂ} (h : Fermionic ψ)
    {x : Fin N → Label n} (hx : ψ x ≠ 0) (a : Orbital n) :
    Fintype.card {i | (x i).1 = a} ≤ 2 := by
  let f : {i | (x i).1 = a} → Fin 2 := fun i => (x i.val).2
  have hi : Function.Injective f := fun i j he =>
    Subtype.ext (distinct h hx (Prod.ext (i.property.trans j.property.symm) he))
  simpa using Fintype.card_le_of_injective f hi

theorem orbital_capacity (N : ℕ) :
    (∃ (ψ : (Fin N → Fin 2) → ℂ) (x : Fin N → Fin 2), Fermionic ψ ∧ ψ x ≠ 0) ↔
      N ≤ 2 := by
  rw [possible_iff,Fintype.card_fin]

/-- Every occupation up to and including 2n² occurs. Beyond it all
antisymmetric amplitudes vanish. -/
theorem shell_capacity (n N : ℕ) :
    (∃ (ψ : (Fin N → Label n) → ℂ) (x : Fin N → Label n), Fermionic ψ ∧ ψ x ≠ 0) ↔
      N ≤ 2*n^2 := by
  rw [possible_iff,card_labels]

open SpinStatistics in
/-- Use the same exchange sign for the field and the electron labels.
The free-field causality condition fixes this sign for spin one half. -/
theorem capacity_from_spin (ψ : (Fin N → Label n) → ℂ) (y : Fin N → Label n)
    (hy : ψ y ≠ 0) (ζ : ℝ) (hζ : ζ = 1 ∨ ζ = -1)
    (hswap : ∀ w i j, i ≠ j → ψ (w ∘ Equiv.swap i j) = -(ζ : ℂ) * ψ w)
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hf : κ ≠ 0 ∨ lam ≠ 0)
    (hc : ((‖κ‖^2 : ℝ) : ℂ) * D x + ((ζ * (-1) * ‖lam‖^2 : ℝ) : ℂ) * D (-x) = 0) :
    N ≤ 2*n^2 ∧ ∀ a : Orbital n, Fintype.card {i | (y i).1 = a} ≤ 2 := by
  have hp (p) : weylSum (-p) = ((-1 : ℝ) : ℂ) • weylSum p := by simp [weylSum_odd]
  obtain ⟨rfl,_⟩ := spin_half_needs_anticommutator D hD x hx hDx κ lam hf (-1) ζ hp hζ hc
  have h : Fermionic ψ := by simpa [Fermionic] using hswap
  exact ⟨(shell_capacity n N).mp ⟨ψ,y,h,hy⟩,per_orbital h hy⟩

theorem first_shells :
    (Fintype.card (Label 1), Fintype.card (Label 2),
      Fintype.card (Label 3), Fintype.card (Label 4)) = (2,8,18,32) := by
  simp only [card_labels]
  norm_num

end
end FromAxioms.ElectronShells
