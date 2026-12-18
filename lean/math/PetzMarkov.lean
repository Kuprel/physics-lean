import math.PetzLocal

/-!
# Quantum Markov states

Conditional mutual information vanishes precisely when a channel on B
alone recovers ABC from AB. The witness is the completed Petz channel of
the partial trace at the BC marginal.
-/
namespace Theory.Petz
open Matrix QuantumChannels RelativeEntropy Composite QuantumCode
  StrongSubadditivity ConditionalInformation
open scoped ComplexOrder Kronecker
noncomputable section

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def forget (B : Type*) [DecidableEq B] (c : C) : Matrix B (B × C) ℂ :=
  Matrix.of fun b j => if (b,c) = j then 1 else 0

theorem forget_sum :
    ∑ c : C, (forget B c)ᴴ * forget B c = 1 := by
  ext ⟨i,c⟩ ⟨j,d⟩
  simp [forget,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,ite_and,apply_ite,
    eq_comm]
  split_ifs <;> simp_all

theorem forget_eq (T : Matrix (B × C) (B × C) ℂ) :
    evolve (forget B) T = ptraceB T := by
  ext i j
  simp [evolve,forget,Matrix.sum_apply,Matrix.mul_apply,ptraceB_apply,apply_ite]

theorem discard_eq (X : Matrix (A × B × C) (A × B × C) ℂ) :
    evolve (extend A (forget B)) X = discardC X := by
  unfold extend
  rw [← amplified]
  ext ⟨a,i⟩ ⟨b,j⟩
  change evolve (forget B) (X.submatrix (Prod.mk a) (Prod.mk b)) i j = _
  rw [forget_eq]
  rfl

variable {ρ : Matrix (A × B × C) (A × B × C) ℂ}

theorem markov_recover (a : B × C) (hp : ρ.PosSemidef)
    (hz : conditionalMutualInformation 1 ρ = 0) :
    amplify (operation (completed (forget B) (ptraceA ρ) a)) (discardC ρ) = ρ := by
  rw [← discard_eq]
  apply local_recovery forget_sum a (ptraceA_posSemidef hp) hp (marginal_support hp)
  rw [discard_eq,forget_eq]
  exact (equality_iff_cmi hp).mpr hz

theorem markov_converse (hp : ρ.PosSemidef) {Φ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ}
    (hc : IsChannel Φ) (hr : amplify Φ (discardC ρ) = ρ) :
    conditionalMutualInformation 1 ρ = 0 := by
  obtain ⟨K,hk,e⟩ := hc.kraus
  have ep : Φ = operation K := LinearMap.ext e
  rw [ep,amplified] at hr
  change evolve (extend A K) (discardC ρ) = ρ at hr
  have hm : evolve K (ptraceB (ptraceA ρ)) = ptraceA ρ := by
    rw [← discardC_commute,← extend_marginal,hr]
  apply (equality_iff_cmi hp).mp
  apply le_antisymm
  · have u := kraus_data_processing (extend_sum A (forget_sum (B := B) (C := C))) hp
      (PosSemidef.one.kronecker (ptraceA_posSemidef hp))
    rwa [discard_eq,extend_tensor,forget_eq] at u
  · have ht : (discardC ρ).PosSemidef :=
      ptraceB_posSemidef (hp.submatrix (Equiv.prodAssoc A B C))
    have v := kraus_data_processing (extend_sum A hk) ht
      (PosSemidef.one.kronecker (ptraceB_posSemidef (ptraceA_posSemidef hp)))
    rwa [hr,extend_tensor,hm] at v

/-- Equivalence with recovery by a completely positive trace-preserving
map from B to BC. There is no restriction on the rank of the marginals. -/
theorem markov_iff [Nonempty B] [Nonempty C] (hp : ρ.PosSemidef) :
    conditionalMutualInformation 1 ρ = 0 ↔
    ∃ Φ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ,
      IsChannel Φ ∧ amplify Φ (discardC ρ) = ρ := by
  constructor
  · intro hz
    obtain ⟨a⟩ : Nonempty (B × C) := inferInstance
    exact ⟨_,channel (completed_sum (forget B) (ptraceA_posSemidef hp) a),markov_recover a hp hz⟩
  · rintro ⟨Φ,hc,hr⟩
    exact markov_converse hp hc hr

end
end Theory.Petz
