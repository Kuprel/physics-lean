import math.FrameInstruments

/-!
# No information without disturbance

Surjectivity of the process after discarding the record is enough.
Every Kraus operator is proportional to a single unitary. In particular
the whole coherent record is a fixed pure state and is independent of
the surviving register, including its off-diagonal entries.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms QuantumCode QuantumChannels KadisonWigner
open Composite Stinespring Measurement Universal
open scoped ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => Matrix ι ι ℂ
variable {K : κ → Matrix ι ι ℂ}

/-- The Kraus list of a unitary channel, padded to an arbitrary size. -/
private theorem padded (U : M) (o : κ) :
    conjugate U = operation (fun i => if i = o then U else 0) := by
  apply LinearMap.ext
  intro X
  rw [conjugate_apply,conjN_apply]
  change _ = evolve _ _
  rw [evolve,Finset.sum_eq_single o]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- Every implementation of a reversible process uses proportional
Kraus operators. No minimality is assumed of the implementation. -/
theorem proportional_kraus [Nonempty κ] (hk : ∑ j, (K j)ᴴ * K j = 1)
    (hr : Reversible (action (operation K))) :
    ∃ (U : M) (z : κ → ℂ), Uᴴ * U = 1 ∧ star z ⬝ᵥ z = 1 ∧ ∀ j, K j = z j • U := by
  obtain ⟨U,hu,ha⟩ := (reversible_iff _).mp hr
  have hc := conjugate_channel hu
  have ag : Agrees (action (operation K)) (conjugate U) := by
    intro X hx
    rw [conjugate_apply,ha X hx]
  have eq : conjugate U = operation K := agrees_unique (fun _ hx => channel_density hc hx)
    ag (fun _ hx => channel_density (channel hk) hx) (action_agrees _)
  obtain ⟨o⟩ := ‹Nonempty κ›
  obtain ⟨W,hw,e⟩ := Stinespring.unique (dilation hc (padded U o)) (dilation hc eq)
  refine ⟨U,fun j => W j o,hu,?_,?_⟩
  · have h : Wᴴ * W = 1 := (mem_unitaryGroup_iff'.mp hw)
    simpa [dotProduct,Matrix.mul_apply,conjTranspose_apply] using
      congrArg (fun D : Matrix κ κ ℂ => D o o) h
  · intro j
    ext a b
    have h := congrArg (fun D : Matrix (κ × ι) ι ℂ => D (j,a) b) e
    have entry (x : κ) : (if x = o then U else 0) a b = if x = o then U a b else 0 := by
      split <;> rfl
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,stack,entry,mul_ite] using h.symm

/-- Factorization holds for every input matrix, even without positivity. -/
theorem record_product [Nonempty κ] (hk : ∑ j, (K j)ᴴ * K j = 1)
    (hr : Reversible (action (operation K))) :
    ∃ (U : M) (z : κ → ℂ), Uᴴ * U = 1 ∧ star z ⬝ᵥ z = 1 ∧
      ∀ X, Measurement.record K X = (U * X * Uᴴ) ⊗ₖ ketbra z z := by
  obtain ⟨U,z,hu,hz,e⟩ := proportional_kraus hk hr
  refine ⟨U,z,hu,hz,fun X => ?_⟩
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [kronecker_apply,ketbra_apply]
  change (K i * X * (K j)ᴴ) a b = _
  rw [e,e,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

/-- A coherent extra register cannot learn anything about the input
if discarding it leaves a reversible action on all probability lists. -/
theorem no_information [Nonempty κ] (hk : ∑ j, (K j)ᴴ * K j = 1)
    (hr : Reversible (action (operation K))) :
    ∃ z : κ → ℂ, star z ⬝ᵥ z = 1 ∧
      ∀ p, Law p → ptraceA (decode _ (jointRecord K p)) = ketbra z z := by
  obtain ⟨U,z,hu,hz,e⟩ := record_product hk hr
  refine ⟨z,hz,fun p hp => ?_⟩
  obtain ⟨hx,_⟩ := law_coordinates hp
  have hrho := record_state _ hk hx.1 hx.2
  rw [jointRecord,decode_table hrho.1.isHermitian,e,ptraceA_kronecker,
    trace_mul_cycle,hu,Matrix.one_mul,hx.2,one_smul]

/-- Any genuine dependence of the readout on the input rules out
reversibility of the channel obtained by forgetting that label. -/
theorem POVM.disturbance {f : κ → ListSpace ι → ℝ} {E : κ → Matrix ι ι ℂ}
    (h : POVM f E) {p q : ListSpace ι} (hp : Law p) (hq : Law q)
    {i : κ} (different : f i p ≠ f i q) :
    ¬ Reversible (action (operation (roots E))) := by
  intro reversible
  have : Nonempty κ := ⟨i⟩
  obtain ⟨z,_,a⟩ := no_information h.normalized reversible
  apply different
  rw [← h.record_probability hp,← h.record_probability hq,a p hp,a q hq]

end
end Theory.FrameTheory
