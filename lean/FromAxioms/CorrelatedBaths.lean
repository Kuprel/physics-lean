import FromAxioms.CaptureBudget

/-!
# Capture with correlated finite baths

The bath marginal is initially thermal. Its joint state with the memory is
arbitrary. Under a unitary interaction the initial mutual information pays
for any excess entropy loss. Summing these actual correlations over each
partition gives the correction to the limiting area bound.
-/
namespace FromAxioms.CorrelatedBaths
open Matrix Shannon Composite Thermal AreaCapacity Filter Topology Real
open scoped ComplexOrder
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

abbrev Joint (A B : Type*) := Matrix (A × B) (A × B) ℂ

def mutualInfo (ρ : Joint A B) :=
  vonNeumann 1 (ptraceB ρ) + vonNeumann 1 (ptraceA ρ) - vonNeumann 1 ρ

def evolve (U : unitaryGroup (A × B) ℂ) (ρ : Joint A B) : Joint A B :=
  (U : Joint A B) * ρ * star (U : Joint A B)

theorem heat [Nonempty B] (E : B → ℝ) {T : ℝ} (ht : 0 < T)
    {ρ : Joint A B} (hp : ρ.PosSemidef) (hr : ρ.trace = 1)
    (hb : ptraceA ρ = density E 1 T) (U : unitaryGroup (A × B) ℂ) :
    let σ := evolve U ρ
    T * (vonNeumann 1 (ptraceB ρ) - vonNeumann 1 (ptraceB σ) - mutualInfo ρ + mutualInfo σ) ≤
      meanEnergy E (fun i => (ptraceA σ i i).re) - meanEnergy E (gibbs E 1 T) ∧
    0 ≤ mutualInfo ρ ∧ 0 ≤ mutualInfo σ := by
  intro σ
  have hu := Capacity.unitary_keeps_states (U : Joint A B) ρ (Unitary.coe_star_mul_self U) hp hr
  have hs : σ.PosSemidef := hu.1
  have htr : σ.trace = 1 := hu.2.1
  have he : vonNeumann 1 σ = vonNeumann 1 ρ := vonNeumann_unitary 1 hp U
  refine ⟨?_, sub_nonneg.mpr (vonNeumann_subadd 1 one_pos hp hr),
    sub_nonneg.mpr (vonNeumann_subadd 1 one_pos hs htr)⟩
  have ht' : (ptraceA σ).trace = 1 := (ptraceA_trace σ).trans htr
  refine le_trans (le_of_eq ?_) (quantum_gibbs_bound E one_pos ht (ptraceA_posSemidef hs) ht')
  unfold mutualInfo
  rw [he,hb]
  ring

/-- Data of one step. Only the bath marginal needs to be Gibbs. -/
def Interaction (T loss corr gain : ℝ) : Prop :=
  ∃ (a b : ℕ) (E : Fin (b + 1) → ℝ) (ρ : Joint (Fin a) (Fin (b + 1)))
    (U : unitaryGroup (Fin a × Fin (b + 1)) ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ptraceA ρ = density E 1 T ∧
    let σ := evolve U ρ
    loss = vonNeumann 1 (ptraceB ρ) - vonNeumann 1 (ptraceB σ) ∧
    corr = mutualInfo ρ ∧
    gain = meanEnergy E (fun i => (ptraceA σ i i).re) - meanEnergy E (gibbs E 1 T)

variable {G ℏ a b s c : ℝ}

def Step (G ℏ a b s c : ℝ) : Prop :=
  a ≤ b ∧ ∃ t q, 0 < t ∧ 2 * t ≤ a + b ∧ q ≤ b - a ∧
    Interaction (hawking G ℏ t) s c q

theorem step (hg : 0 < G) (hh : 0 < ℏ) (h : Step G ℏ a b s c) :
    s - c ≤ Scales.entropy G ℏ 1 1 b - Scales.entropy G ℏ 1 1 a := by
  obtain ⟨hab,t,q,ht,hm,hq,u,v,E,ρ,U,hp,hr,hb,hl,hi,he⟩ := h
  have ht' := hawking_pos hg hh ht
  obtain ⟨hcost,_,hpos⟩ := heat E ht' hp hr hb U
  have hc : hawking G ℏ t * (s - c) ≤ b - a := by
    rw [hl,hi]
    rw [he] at hq
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpos) ht'.le).trans
      (hcost.trans hq)
  rw [hawking_eq hg ht, Scales.temperature] at hc
  simp only [one_pow, mul_one, ← mul_div_right_comm] at hc
  have bound := (div_le_iff₀ (by positivity)).mp hc
  simp only [Scales.entropy, one_mul, mul_one, ← sub_div]
  apply (le_div_iff₀ hh).mpr
  have hdiff := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (b - a) * (4 * π * G) by have := sub_nonneg.mpr hab; positivity)
  linarith


/-- An arbitrary finite partition, with recorded total loss and correlation. -/
def Partition (G ℏ m₀ M loss corr : ℝ) : Prop :=
  ∃ (n : ℕ) (m L I : ℕ → ℝ), m 0 = m₀ ∧ m n = M ∧
    (∀ i < n, Step G ℏ (m i) (m (i+1)) (L i) (I i)) ∧
    loss = ∑ i ∈ Finset.range n, L i ∧ corr = ∑ i ∈ Finset.range n, I i

theorem finite_bound {m₀ M : ℝ} (hg : 0 < G) (hh : 0 < ℏ)
    (h : Partition G ℏ m₀ M s c) :
    s ≤ 4 * π * G * (M ^ 2 - m₀ ^ 2) / ℏ + c := by
  obtain ⟨n,m,L,I,rfl,rfl,hs,rfl,rfl⟩ := h
  have h := Finset.sum_le_sum (s := Finset.range n) fun i hi =>
    step hg hh (hs i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub (fun i => Scales.entropy G ℏ 1 1 (m i)),
    Finset.sum_sub_distrib] at h
  apply sub_le_iff_le_add.mp
  refine h.trans_eq ?_
  simp only [Scales.entropy, one_mul, mul_one]
  ring

/-- The limiting statement with the microscopic source of both sequences
specified. No independence or convergence of the correlations is required. -/
theorem correlatedBaths (loss corr : ℕ → ℝ) (G ℏ m₀ M C D : ℝ)
    (parts : ∀ n, Partition G ℏ m₀ M (loss n) (corr n)) :
    0 < G → 0 < ℏ → (∀ n, corr n ≤ C) →
    Tendsto loss atTop (𝓝 D) → D ≤ 4 * π * G * (M ^ 2 - m₀ ^ 2) / ℏ + C := by
  intro hg hh hc hd
  exact le_of_tendsto hd (Eventually.of_forall fun n =>
    (finite_bound hg hh (parts n)).trans (add_le_add_right (hc n) _))

end
end FromAxioms.CorrelatedBaths

