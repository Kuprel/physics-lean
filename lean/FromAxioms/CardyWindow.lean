import FromAxioms.PhysicalInputs

/-!
# A two-charge Cardy window with explicit errors

The index set can be infinite and labels individual states including
multiplicity. Control of the modular partition function and of its weighted
second moment replaces an assumption on the number of states. Energies in
this calculation are vacuum-shifted. We require positive target energies
in both sectors. There is no estimate here at an extremal endpoint.
-/
namespace FromAxioms.CardyWindow
open Real PhysicalInputs
noncomputable section
variable {ι : Type*}

/-- The inverse temperature that makes βE and the modular vacuum term equal. -/
def beta (c E : ℝ) := π * √(c * E / 6) / E
def vacuum (c b : ℝ) := 4 * π ^ 2 / b * (c / 24)
def center (c E F : ℝ) := beta c E * E + beta c F * F
def offset (c E x : ℝ) := beta c E * (x - E)
def weight (c E F x y : ℝ) := exp (-(beta c E * x + beta c F * y))

theorem saddle {c E : ℝ} (hc : 0 < c) (hE : 0 < E) :
    vacuum c (beta c E) = π * √(c * E / 6) ∧ beta c E * E = π * √(c * E / 6) := by
  have hs := Real.sq_sqrt (show 0 ≤ c * E / 6 by positivity)
  have hr : 0 < √(c * E / 6) := by positivity
  unfold vacuum beta
  constructor
  · field_simp
    nlinarith
  · field_simp

/-- D is the half width in each dimensionless energy. The moment condition
is a bound on the canonical ensemble about the prescribed center, prior to
restriction to the rectangle. τ counts excited states relative to the dual
vacuum after modular inversion. -/
structure Spectrum (x y : ι → ℝ) (s : Finset ι) (c E F D τ Z V : ℝ) : Prop where
  charge : 0 < c
  first : 0 < E
  second : 0 < F
  width : 0 < D
  tail : 0 ≤ τ
  window : ∀ i, i ∈ s ↔ |offset c E (x i)| ≤ D ∧ |offset c F (y i)| ≤ D
  partition : HasSum (fun i => weight c E F (x i) (y i)) Z
  modular : Z = exp (vacuum c (beta c E) + vacuum c (beta c F)) * (1 + τ)
  moment : HasSum (fun i => (offset c E (x i) ^ 2 + offset c F (y i) ^ 2) *
    weight c E F (x i) (y i)) V
  spread : 2 * V ≤ D ^ 2 * Z

variable {x y : ι → ℝ} {s : Finset ι} {c E F D τ Z V : ℝ}

/-- At least half of the Boltzmann weight is in the specified finite window. -/
theorem bounds (H : Spectrum x y s c E F D τ Z V) :
    (s.card : ℝ) * exp (-center c E F - 2 * D) ≤ Z ∧
      Z ≤ 2 * ((s.card : ℝ) * exp (-center c E F + 2 * D)) := by
  classical
  let I (i : ι) : ℝ := if i ∈ s then 1 else 0
  have hi : HasSum I (s.card : ℝ) := by
    have h : HasSum I (∑ i ∈ s, I i) := hasSum_sum_of_ne_finset_zero (f := I) (s := s)
      (fun i h => if_neg h)
    simpa [I] using h
  have inside (i : ι) (h : i ∈ s) :
      exp (-center c E F - 2 * D) ≤ weight c E F (x i) (y i) ∧
      weight c E F (x i) (y i) ≤ exp (-center c E F + 2 * D) := by
    obtain ⟨hx,hy⟩ := (H.window i).mp h
    rw [abs_le, offset] at hx hy
    unfold weight center
    rw [exp_le_exp, exp_le_exp]
    constructor <;> linarith
  constructor
  · refine hasSum_le ?_ (hi.mul_right _) H.partition
    intro i
    by_cases h : i ∈ s
    · simpa [I, h] using (inside i h).1
    · simp only [I, if_neg h, zero_mul]
      exact (exp_pos _).le
  · have hd := H.width
    have h := hasSum_le (fun i => show
        D ^ 2 * weight c E F (x i) (y i) ≤
          D ^ 2 * (I i * exp (-center c E F + 2 * D)) +
          (offset c E (x i) ^ 2 + offset c F (y i) ^ 2) * weight c E F (x i) (y i) from by
        have hw : 0 < weight c E F (x i) (y i) := exp_pos _
        by_cases h : i ∈ s
        · simp only [I, if_pos h, one_mul]
          exact (mul_le_mul_of_nonneg_left (inside i h).2 (sq_nonneg _)).trans
            (le_add_of_nonneg_right (by positivity))
        · simp only [I, if_neg h, zero_mul, mul_zero, zero_add]
          refine mul_le_mul_of_nonneg_right ?_ hw.le
          rw [H.window, not_and_or] at h
          rcases h with h | h
          · nlinarith [sq_abs (offset c E (x i)), sq_nonneg (offset c F (y i))]
          · nlinarith [sq_abs (offset c F (y i)), sq_nonneg (offset c E (x i))])
      (H.partition.mul_left (D ^ 2)) (((hi.mul_right _).mul_left (D ^ 2)).add H.moment)
    apply (mul_le_mul_iff_right₀ (show 0 < D ^ 2 by positivity)).mp
    linarith [H.spread]


/-- Separate errors for the width, the lost canonical weight and the tail. -/
theorem count (H : Spectrum x y s c E F D τ Z V) :
    0 < s.card ∧ |log s.card - BTZ.cardy c E F| ≤ 2 * D + log 2 + log (1 + τ) := by
  have ht := H.tail
  have hz : 0 < Z := by rw [H.modular]; positivity
  obtain ⟨hl,hu⟩ := bounds H
  have hs : 0 < s.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul, mul_zero] at hu
    exact (not_le.mpr hz) hu
  have hs' : 0 < (s.card : ℝ) := by positivity
  have lo := log_le_log (mul_pos hs' (exp_pos _)) hl
  have hi := log_le_log hz hu
  have eq : log Z + center c E F = BTZ.cardy c E F + log (1 + τ) := by
    obtain ⟨hu₁,hu₂⟩ := saddle H.charge H.first
    obtain ⟨hv₁,hv₂⟩ := saddle H.charge H.second
    rw [H.modular, log_mul (exp_pos _).ne' (by positivity), log_exp, hu₁, hv₁,
      center, hu₂, hv₂, BTZ.cardy]
    ring
  rw [log_mul hs'.ne' (exp_pos _).ne', log_exp] at lo
  rw [log_mul (by norm_num) (by positivity), log_mul hs'.ne' (exp_pos _).ne', log_exp] at hi
  have hτ := log_nonneg (show 1 ≤ 1 + τ by linarith)
  have h₂ := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  exact ⟨hs, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Apply the state count at the two BTZ energies, including rotation. -/
theorem rotating {L G p q : ℝ} (hL : 0 < L) (hG : 0 < G) (hq : |q| ≤ p)
    (H : Spectrum x y s (Holography.brownHenneaux L G)
      ((BTZ.mass L G p q * L + BTZ.spin L G p q) / 2)
      ((BTZ.mass L G p q * L - BTZ.spin L G p q) / 2) D τ Z V) :
    CardyEstimate (log s.card) (2 * D + log 2 + log (1 + τ)) L G p q ∧
    |log s.card - BTZ.entropy G p| ≤ 2 * D + log 2 + log (1 + τ) :=
  ⟨(count H).2, entropy_of_count _ _ _ _ _ _ (count H).2 hL hG hq⟩

end
end FromAxioms.CardyWindow
