import math.HolographicReference
import math.CyclicChannel

/-!
# A finite test for the bulk–boundary relative entropy identity

For a d-dimensional logical factor, compare d basis states and one
coherent superposition with the same maximally mixed reference.
Saturation of data processing on those d+1 pairs forces a *single*
channel to reverse the encoding on every matrix, including coherences.
Consequently all relative entropies agree, even at support failures.

For a faithful reference with a cyclic pure state, a single pair
suffices. This includes a nondegenerate Gibbs state and an equal
superposition of all the energy levels.
-/
namespace Theory.HolographicCode
noncomputable section
open Matrix QuantumChannels QuantumCode ComplementRecovery Universal RelativeEntropy
open scoped ComplexOrder

variable {K A B J : Type*} [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Fintype J] {V : Matrix (A × B) K ℂ}

def probe (K : Type*) [Fintype K] [DecidableEq K] : Option K → Matrix K K ℂ
  | some i => single i i 1
  | none => ketbra (fun _ => amp K) (fun _ => amp K)

theorem probe_some (i : K) :
    probe K (some i) = ketbra (Pi.single i 1) (Pi.single i 1) := by
  ext a b
  by_cases hi : i = a <;> by_cases hj : i = b <;>
    simp [probe,ketbra_apply,Pi.single_apply,single_apply,hi,hj,eq_comm]

theorem probe_pos (j : Option K) : (probe K j).PosSemidef := by
  cases j with
  | none => exact ketbra_posSemidef _
  | some i =>
    rw [probe_some]
    exact ketbra_posSemidef _

theorem plus_entry (i j : K) : probe K none i j = (Fintype.card K : ℂ)⁻¹ :=
  amp_sq K

theorem probe_trace [Nonempty K] (j : Option K) : (probe K j).trace = 1 := by
  cases j with
  | some i => simp [probe]
  | none =>
    rw [← flat_trace K]
    simp [Matrix.trace,plus_entry,flat]

/-- Fixing the basis gives diagonal Kraus operators. The full
superposition fixes every remaining matrix multiplier. -/
theorem tests_complete [Nonempty K] (W : J → Matrix K K ℂ)
    (h : ∀ j, evolve W (probe K j) = probe K j) :
    ∀ ρ, evolve W ρ = ρ := by
  have diag (k : J) : W k = diagonal (fun i => W k i i) := by
    ext i j
    rw [diagonal_apply]
    split
    · subst j
      rfl
    next hn =>
      apply QuantumCode.sum_sq (f := fun l => W l i j) _ k
      have t := congrArg (fun R : Matrix K K ℂ => R i i) (h (some j))
      simpa [probe,evolve,Matrix.sum_apply,Matrix.mul_apply,single_apply,ite_and,hn,
        Ne.symm hn,eq_comm] using t
  have e (ρ : Matrix K K ℂ) (i j : K) :
      evolve W ρ i j = (∑ k, W k i i * star (W k j j)) * ρ i j := by
    rw [evolve,Matrix.sum_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diag k,diagonal_conjTranspose,Matrix.mul_diagonal,diagonal_mul,
      diagonal_apply_eq,diagonal_apply_eq,Pi.star_apply]
    ring
  have one (i j : K) : (∑ k, W k i i * star (W k j j)) = 1 := by
    have t := e (probe K none) i j
    rw [h,plus_entry] at t
    exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (t.symm.trans (one_mul _).symm)
  intro ρ
  ext i j
  rw [e,one,one_mul]

variable [Nonempty K]

theorem flat_support {ρ : Matrix K K ℂ} (hp : ρ.PosSemidef) : Supported ρ (flat K) := by
  rw [supported_iff_kernel hp (flat_pos K)]
  intro v hv
  have e : v = 0 := by
    ext i
    have k := congrFun hv i
    rw [flat,mulVec_diagonal] at k
    exact (mul_eq_zero.mp k).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [e,mulVec_zero]

def Calibrated (V : Matrix (A × B) K ℂ) : Prop :=
  ∀ j, relativeEntropy (kept V (probe K j)) (kept V (flat K)) =
       relativeEntropy (probe K j) (flat K)

section Pair
variable {γ σ : Matrix K K ℂ} {v : K → ℂ}

private def roundTrip (V : Matrix (A × B) K ℂ) (γ : Matrix K K ℂ) (a : K)
    (i : A × (A ⊕ B)) := Petz.completed (block V) γ a i.2 * block V i.1

omit [Nonempty K] [DecidableEq A] in
private theorem roundTrip_eq (V : Matrix (A × B) K ℂ) (γ : Matrix K K ℂ) (a : K)
    (ρ : Matrix K K ℂ) :
    evolve (roundTrip V γ a) ρ = evolve (Petz.completed (block V) γ a) (kept V ρ) := by
  rw [kept,Stinespring.reduce]
  change _ = operation (Petz.completed (block V) γ a) (∑ i, block V i * ρ * (block V i)ᴴ)
  simp only [map_sum,composition,evolve,Fintype.sum_prod_type,roundTrip]

omit [Nonempty K] [DecidableEq A] in
private theorem roundTrip_complete (hv : Vᴴ * V = 1) (hg : γ.PosSemidef) (a : K) :
    (∑ i, (roundTrip V γ a i)ᴴ * roundTrip V γ a i) = 1 := by
  let L := Petz.completed (block V) γ a
  have entry (i : A) (j : A ⊕ B) : (roundTrip V γ a (i,j))ᴴ * roundTrip V γ a (i,j) =
      (block V i)ᴴ * ((L j)ᴴ * L j) * block V i := by
    simp only [roundTrip,L,conjTranspose_mul,Matrix.mul_assoc]
  have comp : (∑ j, (L j)ᴴ * L j) = 1 := Petz.completed_sum _ hg a
  rw [Fintype.sum_prod_type]
  simp only [entry,← Matrix.sum_mul,← Matrix.mul_sum,comp,Matrix.mul_one,complete hv]

omit [Nonempty K] [DecidableEq A] in
private theorem roundTrip_fixed (hv : Vᴴ * V = 1) (hg : γ.PosSemidef) (hp : σ.PosSemidef)
    (hs : Supported σ γ) (a : K)
    (e : relativeEntropy (kept V σ) (kept V γ) = relativeEntropy σ γ) :
    evolve (roundTrip V γ a) σ = σ := by
  rw [roundTrip_eq,kept,Stinespring.reduce]
  unfold kept at e
  rw [Stinespring.reduce,Stinespring.reduce V γ] at e
  exact (Petz.completed_eq (block V) hg a (evolve_pos _ hp) (support_evolve _ hs)).trans
    (((Petz.kraus_iff (complete hv) hp hg hs).mp e).1)

omit [Nonempty K] [DecidableEq A] in
/-- If the two input states are a faithful reference and a cyclic ray,
one relative-entropy equality makes the completed Petz decoder work on
every matrix, including off-diagonal matrix units. -/
theorem cyclic_decoder (hv : Vᴴ * V = 1) (hg : γ.PosSemidef) (hf : Supported 1 γ)
    (hn : star v ⬝ᵥ v = 1) (cyc : CyclicChannel.Cyclic γ (ketbra v v))
    (e : relativeEntropy (kept V (ketbra v v)) (kept V γ) = relativeEntropy (ketbra v v) γ)
    (a : K) (ρ : Matrix K K ℂ) :
    evolve (Petz.completed (block V) γ a) (kept V ρ) = ρ := by
  have hs : Supported (ketbra v v) γ := by
    rw [supported_iff_kernel (ketbra_posSemidef _) hg]
    intro x hx
    have z := (supported_iff_kernel PosSemidef.one hg).mp hf x hx
    rw [Matrix.one_mulVec] at z
    rw [z,mulVec_zero]
  rw [← roundTrip_eq]
  exact CyclicChannel.identity (roundTrip_complete hv hg a) hg hf
    (roundTrip_fixed hv hg hg (fun _ _ h => h) a (by rw [RelativeEntropy.self,RelativeEntropy.self]))
    hn cyc (roundTrip_fixed hv hg (ketbra_posSemidef _) hs a e) ρ

/-- One scalar comparison characterizes recovery. The cyclicity test
uses powers of the reference state on the selected vector. -/
theorem cyclic_iff (hv : Vᴴ * V = 1) (hg : γ.PosSemidef) (hf : Supported 1 γ)
    (hn : star v ⬝ᵥ v = 1) (cyc : CyclicChannel.Cyclic γ (ketbra v v)) :
    relativeEntropy (kept V (ketbra v v)) (kept V γ) = relativeEntropy (ketbra v v) γ ↔
      Reconstructs V := by
  rw [← criterion hv]
  constructor
  · intro e
    obtain ⟨a⟩ := ‹Nonempty K›
    exact ⟨operation (Petz.completed (block V) γ a),channel (Petz.completed_sum _ hg a),
      cyclic_decoder hv hg hf hn cyc e a⟩
  intro h
  exact relative hv h (ketbra_posSemidef _) hg

end Pair

omit [DecidableEq A] in
theorem decoder (hv : Vᴴ * V = 1) (h : Calibrated V) (a : K) (ρ : Matrix K K ℂ) :
    evolve (Petz.completed (block V) (flat K) a) (kept V ρ) = ρ := by
  rw [← roundTrip_eq]
  exact tests_complete _ (fun j =>
    roundTrip_fixed hv (flat_pos K) (probe_pos j) (flat_support (probe_pos j)) a (h j)) ρ


theorem calibration_iff (hv : Vᴴ * V = 1) :
    Calibrated V ↔ Reconstructs V := by
  rw [← criterion hv]
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty K›
    exact ⟨operation (Petz.completed (block V) (flat K) a),
      channel (Petz.completed_sum _ (flat_pos K) a),decoder hv h a⟩
  exact fun h j => relative hv h (probe_pos j) (flat_pos K)

theorem relative_iff (hv : Vᴴ * V = 1) :
    (∀ ρ σ : Matrix K K ℂ, ρ.PosSemidef → ρ.trace = 1 → σ.PosSemidef → σ.trace = 1 →
       relativeEntropy (kept V ρ) (kept V σ) = relativeEntropy ρ σ) ↔ Reconstructs V := by
  constructor
  · intro h
    exact (calibration_iff hv).mp fun j =>
      h _ _ (probe_pos j) (probe_trace j) (flat_pos K) (flat_trace K)
  exact fun h _ _ hp _ hq _ => relative hv ((criterion hv).mpr h) hp hq

end
end Theory.HolographicCode
