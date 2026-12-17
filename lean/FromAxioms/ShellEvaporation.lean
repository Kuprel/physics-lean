import FromAxioms.PacketEmission
import FromAxioms.RadiationState

/-!
# Unitary black-hole evaporation in a finite packet model

The alphabet may grow with the run length. The field supplies a large
enough degeneracy to hide the input and any labels of the energy levels.
For sharp mass at every cut, take one positive energy shell per packet.
All energy and area data in that model come from the same mass schedule.

This is an existence construction. It does not derive an emission dynamics
or a packet spectrum from semiclassical field equations.
-/

namespace FromAxioms.ShellEvaporation
open Matrix Filter PacketCode PacketGibbs PacketEmission
open scoped Topology
noncomputable section

/-! ### Finite field and the code for arbitrary local Gibbs weights -/

variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]

/-- Enough field elements for the labels, and n distinct nonzero nodes. -/
def size (a n : ℕ) := (Nat.exists_infinite_primes (max a (n+2))).choose

theorem large (a n : ℕ) : max a (n+2) ≤ size a n :=
  (Nat.exists_infinite_primes (max a (n+2))).choose_spec.1

instance prime (a n : ℕ) : Fact (size a n).Prime :=
  ⟨(Nat.exists_infinite_primes (max a (n+2))).choose_spec.2⟩

abbrev Alphabet (a n : ℕ) := ZMod (size a n)

def nodes (a n : ℕ) : Fin n ↪ (Alphabet a n)ˣ :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_units, ZMod.card]
    have := large a n
    omega)).some

def points (a n : ℕ) : Fin n ↪ Alphabet a n :=
  (nodes a n).trans ⟨Units.val, Units.val_injective⟩

def label (A : Type) [Fintype A] (n : ℕ) : A ↪ Alphabet (Fintype.card A) n :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [ZMod.card]
    exact (le_max_left _ _).trans (large _ _))).some

abbrev Packet (d n : ℕ) (L : Type) [Fintype L] :=
  L × Alphabet (Fintype.card (Fin d × (Fin n → L))) n

def radiation (d : ℕ) {n : ℕ} (E : Fin n → L → ℝ) (T : Fin n → ℝ) :
    Matrix (Fin n → Packet d n L) (Fin d) ℂ :=
  encoder (words (m := (n-1)/2) (points _ n) (label _ n)) (probability E T)

/-- Even nonuniform prescribed Gibbs factors can be realized exactly with
a field degeneracy at each energy. Energy balance is treated below. -/
theorem thermal (d : ℕ) {n : ℕ} (hn : 0 < n) (E : Fin n → L → ℝ) (T : Fin n → ℝ) :
    let V := radiation d E T
    Vᴴ * V = 1 ∧
      ∀ s : Finset (Fin n), 2 * s.card < n → ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.trace = 1 →
        marginal s (V * ρ * Vᴴ) = product (fun i z => E i z.1) T s := by
  let a := Fintype.card (Fin d × (Fin n → L))
  have h := code (m := (n-1)/2) E T (points a n) (label (Fin d × (Fin n → L)) n)
    (fun i => (nodes a n i).ne_zero) (by omega)
  exact ⟨h.1, fun s hs => h.2 s (by omega)⟩

/-! ### Sharp mass and a fixed energy at each step -/

abbrev Shell (d n : ℕ) := Packet d n Unit

theorem enough (d n : ℕ) : d ≤ Fintype.card (Shell d n) ∧ 1 < Fintype.card (Shell d n) := by
  have h := large d n
  simp [Shell, Packet, Alphabet, ZMod.card]
  omega

/-- Position i starts with n−i packets still to be emitted. -/
def levels (G ℏ : ℝ) (d n : ℕ) (i : Fin n) (_ : Unit) :=
  gap G ℏ (Fintype.card (Shell d n)) (n - i.val)

def temperatures (G ℏ : ℝ) (d n : ℕ) (i : Fin n) :=
  temp G ℏ (Fintype.card (Shell d n)) (n - i.val)

def output (G ℏ : ℝ) (d n : ℕ) := radiation d (levels G ℏ d n) (temperatures G ℏ d n)

/-- The terminal memory in the base case of `Emits`. -/
def finalDim (d n : ℕ) := Fintype.card (Fin 0 → Shell d n)

def maxEntropy (G ℏ : ℝ) (d n : ℕ) := RadiationState.maxEntropy (output G ℏ d n)

def err (G ℏ : ℝ) (d n : ℕ) := RadiationState.error (output G ℏ d n)
  (fun i z => levels G ℏ d n i z.1) (temperatures G ℏ d n)

variable {G ℏ : ℝ} {d n : ℕ}

/-- The same shell energies used in the Gibbs factors telescope to the
initial mass. Every packet carries positive energy at positive temperature. -/
theorem energy_budget (hG : 0 < G) (hh : 0 < ℏ) (d n : ℕ) :
    (∑ i : Fin n, levels G ℏ d n i ()) = mass G ℏ (Fintype.card (Shell d n)) n ∧
    ∀ i : Fin n, 0 < levels G ℏ d n i () ∧ 0 < temperatures G ℏ d n i := by
  have sum (q r : ℕ) : (∑ i : Fin r, gap G ℏ q (r-i.val)) = mass G ℏ q r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
      simp [gap]
  refine ⟨sum _ _, fun i => ?_⟩
  unfold levels temperatures
  rw [show n - i.val = (n - i.val - 1) + 1 by omega]
  have h := step_laws hG hh (enough d n).2 (n - i.val - 1)
  exact ⟨h.1,h.2.2.1⟩

theorem memory_size (hG : 0 < G) (hh : 0 < ℏ) (d n r : ℕ) :
    let M := mass G ℏ (Fintype.card (Shell d n)) r
    (Fintype.card (Fin r → Shell d n) : ℝ) =
      Real.exp (Scales.area G 1 M / (4 * G * ℏ)) ∧
    Scales.entropy G ℏ 1 1 M = Scales.area G 1 M / (4 * G * ℏ) := by
  intro M
  constructor
  · simpa [M, capacity] using (allowance hG hh (enough d n).2 r).symm
  · simpa [mul_assoc] using Scales.entropy_eq_area_law G ℏ 1 1 M hG hh one_pos

theorem isometric (G ℏ : ℝ) (d : ℕ) (hn : 0 < n) :
    (output G ℏ d n)ᴴ * output G ℏ d n = 1 :=
  (thermal d hn (levels G ℏ d n) (temperatures G ℏ d n)).1

theorem sequence (hG : 0 < G) (hh : 0 < ℏ) (d : ℕ) (hn : 0 < n) :
    Emits G ℏ (Shell d n) n (Fin d) (output G ℏ d n) := by
  cases n with
  | zero => omega
  | succ r =>
    apply sequential hG hh (enough d (r+1)).2 _ (isometric _ _ _ hn)
    rw [Fintype.card_fin]
    exact (enough _ _).1.trans (Nat.le_self_pow (by omega) _)

/-- Exact, simultaneously over all states and positions. -/
theorem small_marginal (G ℏ : ℝ) (d : ℕ) (s : Finset (Fin n)) (hs : 2 * s.card < n)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (ht : ρ.trace = 1) :
    let V := output G ℏ d n
    marginal s (V * ρ * Vᴴ) =
      product (fun i z => levels G ℏ d n i z.1) (temperatures G ℏ d n) s :=
  (thermal d (by omega : 0 < n) (levels G ℏ d n) (temperatures G ℏ d n)).2 s hs ρ ht

theorem exact_error (G ℏ : ℝ) (d : ℕ) {k : ℕ} (hk : 2*k < n) : err G ℏ d n k = 0 := by
  apply RadiationState.error_zero
  intro s hs
  exact small_marginal G ℏ d s (by omega)

/-- A single family supplies the sequential maps, the terminal dimension,
the entropy and the supremum of the trace distances. -/
theorem unitary_evaporation (hG : 0 < G) (hh : 0 < ℏ) (d : ℕ) (hn : 0 < n) :
    let V := output G ℏ d n
    Emits G ℏ (Shell d n) n (Fin d) V ∧ Vᴴ * V = 1 ∧
    finalDim d n = 1 ∧ maxEntropy G ℏ d n = 0 ∧
    (∑ i : Fin n, levels G ℏ d n i ()) = mass G ℏ (Fintype.card (Shell d n)) n ∧
    (∀ i : Fin n, 0 < levels G ℏ d n i () ∧ 0 < temperatures G ℏ d n i) ∧
    ∀ k, 2*k < n → err G ℏ d n k = 0 :=
  ⟨sequence hG hh d hn, isometric G ℏ d hn, by simp [finalDim],
   RadiationState.maxEntropy_zero _ (isometric G ℏ d hn),
   (energy_budget hG hh d n).1, (energy_budget hG hh d n).2, fun _ => exact_error G ℏ d⟩

/-- The quantifiers of `UnsolvedTargets.evaporation` with the data above. -/
theorem evaporation (hG : 0 < G) (hh : 0 < ℏ) :
    ∀ d, 2 ≤ d → (∀ᶠ n in atTop, finalDim d n = 1 ∧ maxEntropy G ℏ d n = 0) ∧
      ∀ k, Tendsto (fun n => err G ℏ d n k) atTop (𝓝 0) := by
  intro d _
  constructor
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,_,hd,he,_⟩ := unitary_evaporation hG hh d hn
    exact ⟨hd,he⟩
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (2*k)] with n hn
    exact (exact_error G ℏ d hn).symm

end
end FromAxioms.ShellEvaporation
