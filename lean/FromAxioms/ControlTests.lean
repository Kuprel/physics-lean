import FromAxioms.QuantumOrder

/-!
# Stability and causal independence for arbitrary laboratory settings

These statements specialize the instrument and pointer results to the
probabilities and state tests in the finite measurement and order questions.
Both spatiotemporal comparisons use the same families of laboratory devices.
-/
namespace FromAxioms.ControlTests
open Matrix StableRecords QuantumOrder Measurement
open scoped ComplexOrder
noncomputable section

theorem stable {d m n : ℕ} (P : Fin m → Mat (Fin d)) (hP : Projective P)
    (K : Fin n → Mat (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1) :
    (∀ i (ρ : Mat (Fin d)), ρ.PosSemidef ∧ ρ.trace = 1 → P i * ρ = ρ →
      ∀ t : ℕ, P i * ((step K)^[t] ρ) = (step K)^[t] ρ) ↔
    ∀ i j, (1 - P i) * K j * P i = 0 := by
  rw [← stable_iff _ hP K hK]
  constructor
  · intro h i ρ hp ht he t
    refine ⟨?_,?_,h i ρ ⟨hp,ht⟩ he t⟩
    · induction t with
      | zero => exact hp
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact posSemidef_sum _ fun j _ => ih.mul_mul_conjTranspose_same (K j)
    · induction t with
      | zero => exact ht
      | succ t ih => rw [Function.iterate_succ_apply',trace_step,hK,one_mul,ih]
  · exact fun h i ρ hp he t => (h i ρ hp.1 hp.2 he t).2.2

theorem records {d m : ℕ} (ρ : Mat (Fin d)) (K : Fin m → Mat (Fin d)) :
    let w := fun i => (Measurement.branch K ρ i).trace.re
    (∃ i j, i ≠ j ∧ 0 < w i ∧ 0 < w j) → ¬∃ i, ∀ j, j ≠ i → w j = 0 := by
  rintro w ⟨i,j,hij,hi,hj⟩ ⟨l,hl⟩
  by_cases h : i = l
  · exact hj.ne' (hl j (h ▸ hij.symm))
  · exact hi.ne' (hl i h)

def Independent {X Y A : Type} (p : X → Y → A → ℝ) :=
  ∀ x y y' a, p x y a = p x y' a

theorem switch_test {X Y A B N I J : Type} [Fintype A] [Fintype B]
    [Fintype N] [DecidableEq N] [Fintype I] [Fintype J]
    (D : Mat Bit) (ht : D.trace = 1) (ρ : Mat N) (σ : Mat (N × N))
    (K : X → Device A I N) (L : Y → Device B J N)
    (hk : ∀ x, complete (K x)) (hl : ∀ y, complete (L y)) :
    let R := run Qubit.σx Qubit.σz D (Qubit.ρ 1 0 0)
    plus R ≠ plus (dephase R) ∧
      Independent (fun x y => first ρ (K x) (L y)) ∧
      Independent (fun y x => secondOrder ρ (K x) (L y)) ∧
      Independent (fun x y a => (∑ b, joint σ (K x) (L y) a b).re) ∧
      Independent (fun y x b => (∑ a, joint σ (K x) (L y) a b).re) := by
  dsimp only [Independent]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [(distinguish D ht).1,(distinguish D ht).2]
    norm_num
  · intro x y z a
    rw [earlier _ _ (hl y),earlier _ _ (hl z)]
  · intro y x z b
    rw [QuantumOrder.reverse,QuantumOrder.reverse,earlier _ _ (hk x),earlier _ _ (hk z)]
  · intro x y z a
    rw [space_left _ _ (hl y),space_left _ _ (hl z)]
  · intro y x z b
    rw [space_right _ (hk x),space_right _ (hk z)]

end
end FromAxioms.ControlTests
