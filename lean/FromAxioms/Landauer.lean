import FromAxioms.Thermal
import FromAxioms.AreaCapacity

/-!
# Erasure with a finite heat bath

The record and the bath start independently. A unitary acts on both together.
If the record loses entropy, the bath must gain at least that much, including
any correlations created by the unitary. The quantum Gibbs inequality then gives
the heat cost at fixed bath energies. See Reeb and Wolf (2014), Theorem 3.

The bath can finish in a state with off-diagonal entries. No equilibrium assumption
is made about the final state. Applying this to a growing horizon would require a
separate model for the bath and its changing temperature.
-/

namespace FromAxioms.Landauer

open Matrix Composite Shannon Thermal
open scoped Kronecker ComplexOrder

noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The joint output of the memory and bath. -/
def output (U : unitaryGroup (A × B) ℂ) (ρ : Matrix A A ℂ) (τ : Matrix B B ℂ) :=
  (U : Matrix (A × B) (A × B) ℂ) * (ρ ⊗ₖ τ) * star (U : Matrix (A × B) (A × B) ℂ)

/-- Subadditivity is an equality on the initial product. -/
theorem product_entropy {k : ℝ} (hk : 0 < k)
    {ρ : Matrix A A ℂ} {τ : Matrix B B ℂ}
    (hp : ρ.PosSemidef) (hr : ρ.trace = 1) (hq : τ.PosSemidef) (ht : τ.trace = 1) :
    vonNeumann k (ρ ⊗ₖ τ) = vonNeumann k ρ + vonNeumann k τ := by
  have tr : (ρ ⊗ₖ τ).trace = 1 := by rw [trace_kronecker, hr, ht, one_mul]
  have h := vonNeumann_subadd_eq_iff k hk (hp.kronecker hq) tr
  rw [ptraceB_kronecker, ptraceA_kronecker, hr, ht, one_smul, one_smul] at h
  exact h.mpr rfl

/-- Entropy lost by the memory is gained by the bath. Equality holds precisely
when the final joint state is the product of its two marginals. -/
theorem entropy_transfer {k : ℝ} (hk : 0 < k)
    {ρ : Matrix A A ℂ} {τ : Matrix B B ℂ}
    (hp : ρ.PosSemidef) (hr : ρ.trace = 1) (hq : τ.PosSemidef) (ht : τ.trace = 1)
    (U : unitaryGroup (A × B) ℂ) :
    let σ := output U ρ τ
    (σ.PosSemidef ∧ σ.trace = 1) ∧
    vonNeumann k ρ - vonNeumann k (ptraceB σ) ≤ vonNeumann k (ptraceA σ) - vonNeumann k τ ∧
    (vonNeumann k ρ - vonNeumann k (ptraceB σ) = vonNeumann k (ptraceA σ) - vonNeumann k τ ↔
      σ = ptraceB σ ⊗ₖ ptraceA σ) := by
  intro σ
  have tr : (ρ ⊗ₖ τ).trace = 1 := by rw [trace_kronecker, hr, ht, one_mul]
  have hu := Capacity.unitary_keeps_states (U : Matrix (A × B) (A × B) ℂ)
    (ρ ⊗ₖ τ) (Unitary.coe_star_mul_self U) (hp.kronecker hq) tr
  have hs : σ.PosSemidef := hu.1
  have htr : σ.trace = 1 := hu.2.1
  have ent : vonNeumann k σ = vonNeumann k ρ + vonNeumann k τ :=
    (vonNeumann_unitary k (hp.kronecker hq) U).trans (product_entropy hk hp hr hq ht)
  refine ⟨⟨hs, htr⟩, ?_, ?_⟩
  · linarith only [ent, vonNeumann_subadd k hk hs htr]
  · rw [← vonNeumann_subadd_eq_iff k hk hs htr, ent]
    constructor <;> intro h <;> linarith only [h]

/-- **Landauer's bound.** The increase of the bath's mean energy covers the
memory's entropy loss times the initial bath temperature. -/
theorem heat_cost [Nonempty B] (E : B → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    {ρ : Matrix A A ℂ} (hp : ρ.PosSemidef) (hr : ρ.trace = 1)
    (U : unitaryGroup (A × B) ℂ) :
    let σ := output U ρ (density E k T)
    T * (vonNeumann k ρ - vonNeumann k (ptraceB σ)) ≤
      meanEnergy E (fun i => (ptraceA σ i i).re) - meanEnergy E (gibbs E k T) := by
  intro σ
  obtain ⟨hq, htr⟩ := density_state E k T
  obtain ⟨⟨hs, hs1⟩, loss, -⟩ := entropy_transfer hk hp hr hq htr U
  have hb : (ptraceA σ).trace = 1 := (ptraceA_trace σ).trans hs1
  exact (mul_le_mul_of_nonneg_left loss ht.le).trans
    (quantum_gibbs_bound E hk ht (ptraceA_posSemidef hs) hb)

open AreaCapacity Filter Topology

/-- One finite experiment with measured entropy loss and energy gain, in units
k_B = 1. The memory and bath sizes can vary from one experiment to another. -/
def FiniteStep (T loss gain : ℝ) : Prop :=
  ∃ (a b : ℕ) (E : Fin (b + 1) → ℝ) (ρ : Matrix (Fin a) (Fin a) ℂ)
    (U : unitaryGroup (Fin a × Fin (b + 1)) ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
    let σ := output U ρ (density E 1 T)
    loss = vonNeumann 1 ρ - vonNeumann 1 (ptraceB σ) ∧
    gain = meanEnergy E (fun i => (ptraceA σ i i).re) - meanEnergy E (gibbs E 1 T)

theorem step_cost {T loss gain : ℝ} (ht : 0 < T) (h : FiniteStep T loss gain) :
    T * loss ≤ gain := by
  obtain ⟨a, b, E, ρ, U, hp, hr, hL, hQ⟩ := h
  rw [hL, hQ]
  exact heat_cost E one_pos ht hp hr U

/-- Physical input at mass m. For small positive mass increments h, finite
experiments at the current temperature reproduce both changes up to o(h).
The two errors are expressed per unit mass. -/
def LocalBath {M : ℝ} (p : Transfer M) (T m : ℝ) : Prop :=
  ∃ e f : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      FiniteStep T (p.entropy (m + h) - p.entropy m + e h * h) ((1 + f h) * h)

/-- The differential law follows by taking right limits of finite experiments.
This does not assert that a given region admits such an approximation. -/
theorem heat_law {R : Region} {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ)
    (baths : ∀ M (p : Transfer M), R.available M p → ∀ m ∈ Set.Ioo 0 M,
      LocalBath p (hawking G ℏ m) m) : HeatLaw R G ℏ := by
  intro M p hp m hm
  obtain ⟨e, f, he, hf, steps⟩ := baths M p hp m hm
  have slope := (p.smooth m hm).hasDerivAt.tendsto_slope_zero_right
  have lhs := ((slope.add he).const_mul (hawking G ℏ m))
  have rhs := hf.const_add 1
  rw [add_zero] at lhs rhs
  refine le_of_tendsto_of_tendsto lhs rhs ?_
  filter_upwards [steps, self_mem_nhdsWithin] with h step pos
  have hpos : 0 < h := pos
  have bound := step_cost (hawking_pos hG hh hm.1) step
  change hawking G ℏ m * (h⁻¹ • (p.entropy (m + h) - p.entropy m) + e h) ≤ 1 + f h
  rw [smul_eq_mul, ← div_eq_inv_mul]
  apply (mul_le_mul_iff_left₀ hpos).mp
  rwa [mul_assoc, add_mul, div_mul_cancel₀ _ hpos.ne']

end

end FromAxioms.Landauer
