import FromAxioms.PhysicalInputs
import FromAxioms.Charges

/-!
# Separating field tests from the particle inventory

A transverse response for arbitrary test potentials is stronger than
conservation on solutions only. In the specified vector ansatz a single
null momentum detects the mass term. Anomaly cancellation fixes charges for
a restricted family but leaves the number of copies and possible extra
vectorlike multiplets undetermined. These are statements about the stated
tests, not an independence theorem for the complete physical theory.
-/

namespace FromAxioms.SpeciesConstraints
open Matrix Forces PhysicalInputs Charges
noncomputable section

/-- The longitudinal projection of the massless part vanishes on the
null cone for all coefficients. A potential with k·A nonzero detects m². -/
theorem photon_of_null_test {D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    {a b m : ℝ} (form : VectorEquation D a b m)
    (test : ∑ i, sgn i * (![1,1,0,0] : Fin 4 → ℝ) i *
      D ![1,1,0,0] ![0,1,0,0] i = 0) : MasslessPhoton m := by
  unfold VectorEquation at form
  simp only [form, mul_add, Finset.sum_add_distrib, divergence_candidate1] at test
  norm_num [ksq_eq, Fin.sum_univ_four, vec4_2, vec4_3, sgn_1] at test
  exact test

theorem transverse_iff {D : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    {a b m : ℝ} (form : VectorEquation D a b m) :
    (∀ k A, ∑ i, sgn i * k i * D k A i = 0) ↔ MasslessPhoton m ∧ b = -a := by
  constructor
  · intro h
    have hm := photon_of_null_test form (h _ _)
    exact ⟨hm,(maxwell_for_photon _ _ _ _ form hm).mp h⟩
  · rintro ⟨hm,hb⟩
    exact (maxwell_for_photon _ _ _ _ form hm).mpr hb

def copies (f : List Kind) : ℕ → List Kind
  | 0 => []
  | n + 1 => f ++ copies f n

theorem sums (f : List Kind) (n : ℕ) :
    strongSum (copies f n) = n * strongSum f ∧ weakSum (copies f n) = n * weakSum f ∧
    gravitySum (copies f n) = n * gravitySum f ∧ cubicSum (copies f n) = n * cubicSum f := by
  induction n with
  | zero => simp [copies, strongSum, weakSum, gravitySum, cubicSum]
  | succ n ih =>
    obtain ⟨hs,hw,hg,hc⟩ := ih
    simp only [copies, strongSum_append, weakSum_append, gravitySum_append, cubicSum_append,
      hs, hw, hg, hc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, and_self]

theorem consistent_copies (f : List Kind) {n : ℕ} (hn : 0 < n) :
    Consistent (copies f n) ↔ Consistent f := by
  obtain ⟨hs,hw,hg,hc⟩ := sums f n
  simp [Consistent, hs, hw, hg, hc, hn.ne']

theorem families {n : ℕ} (hn : 0 < n) (q e : ℝ) :
    Consistent (copies (family q e) n) ↔ q = 2 / 3 ∧ e = -1 :=
  (consistent_copies _ hn).trans (charges_forced _ _)

/-- The space of lists passing the four tests has no finite length bound. -/
theorem unbounded (n : ℕ) : ∃ f : List Kind, Consistent f ∧ n < f.length := by
  refine ⟨copies (family (2/3) (-1)) (n+1),
    (families (Nat.succ_pos _) _ _).mpr ⟨rfl,rfl⟩, ?_⟩
  have len (k : ℕ) : (copies (family (2/3) (-1)) k).length = 5 * k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [copies, List.length_append, ih]
      change 5 + 5 * k = 5 * (k + 1)
      omega
  rw [len]
  omega

/-- Equal left- and right-handed representations contribute oppositely
even at arbitrary hypercharge, colour multiplicity and weak multiplicity. -/
theorem vectorlike (f : List Kind) (c w : ℕ) (y : ℝ) :
    Consistent (f ++ [⟨c,w,1,y⟩, ⟨c,w,-1,y⟩]) ↔ Consistent f := by
  unfold Consistent
  rw [strongSum_append, weakSum_append, gravitySum_append, cubicSum_append]
  by_cases hc : c = 3 <;> by_cases hw : w = 2 <;>
    simp [strongSum, weakSum, gravitySum, cubicSum, hc, hw]

end
end FromAxioms.SpeciesConstraints
