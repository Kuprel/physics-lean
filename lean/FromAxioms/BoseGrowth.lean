import FromAxioms.FiniteParticles

/-!
# Unbounded bosonic creation

Pick a nonzero coordinate of the wave function. Test on normalized
states with all particles already in that coordinate. One coefficient
of the output alone grows as √(n+1).
-/
namespace FromAxioms.BoseGrowth
noncomputable section
open DiagonalEnergy ExchangeSpace FockSlices FockInsertion FockSteps FiniteParticles

variable {M : Type*}

theorem repeat_entry (v : Space M) (i : M) (f : Full M) (n : ℕ) :
    put 1 v f (List.replicate (n+1) i) =
      ((n : ℂ) + 1) * v i * f (List.replicate n i) := by
  induction n generalizing f with
  | zero => simp [put]
  | succ n ih =>
    rw [List.replicate_succ, put, ih, slice_eval, ← List.replicate_succ, Nat.cast_succ]
    ring

def filled (i : M) (n : ℕ) : L M 1 n := by
  classical
  refine ⟨⟨ket (List.replicate n i) 1, ?_⟩, ?_⟩
  · intro p a b q
    have h : p ++ a::b::q = List.replicate n i ↔ p ++ b::a::q = List.replicate n i := by
      simp only [List.eq_replicate_iff, List.length_append, List.length_cons, List.mem_append,
        List.mem_cons]
      grind
    by_cases e : p ++ a::b::q = List.replicate n i
    · rw [e, h.mp e, one_mul]
    rw [ket, lp.single_apply_ne _ _ _ e, lp.single_apply_ne _ _ _ (mt h.mpr e), mul_zero]
  · intro w hw
    exact lp.single_apply_ne _ _ _ (fun h => hw (by rw [h, List.length_replicate]))

theorem filled_norm (i : M) (n : ℕ) : ‖filled i n‖ = 1 := by
  classical
  change ‖ket (List.replicate n i) (1 : ℂ)‖ = 1
  simp [ket, lp.norm_single]

theorem grows (v : Space M) (i : M) (n : ℕ) :
    root n * ‖v i‖ ≤ ‖up bose v n (filled i n)‖ := by
  classical
  have hn := Complex.ofReal_ne_zero.mpr (positive n).ne'
  have hs : (root n : ℂ)^2 = n + 1 := by exact_mod_cast FockSteps.square n
  have ha : vec (up bose v n (filled i n)) (List.replicate (n+1) i) = (root n : ℂ) * v i := by
    change (root n : ℂ)⁻¹ * vec (raw bose v (filled i n)) _ = _
    rw [raw_apply, repeat_entry, ← hs]
    have hi : vec (filled i n) (List.replicate n i) = 1 := lp.single_apply_self _ _ _
    rw [hi]
    field_simp
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
    (vec (up bose v n (filled i n))) (List.replicate (n+1) i)
  rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (positive n)] at h
  exact h

private theorem in_sum (v : Space M) (n : ℕ) (x : L M 1 n) :
    ‖up bose v n x‖ ≤ ‖create bose v (FiniteParticles.pure n x)‖ := by
  have h : (FiniteParticles.pure n x).val n = x :=
    lp.single_apply_self (E := fun k => ↥(L M 1 k)) _ _ _
  have he : (create bose v (FiniteParticles.pure n x)).val (n+1) = up bose v n x :=
    congrArg (up bose v n) h
  exact (congrArg norm he).symm.le.trans
    (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
      (create bose v (FiniteParticles.pure n x)).val (n+1))

theorem unbounded {v : Space M} (hv : v ≠ 0) (C : ℝ) :
    ∃ f : D M 1, ‖f‖ = 1 ∧ C < ‖create bose v f‖ := by
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (lp.ext (funext h))
  obtain ⟨i,hi⟩ := hi
  have hp := norm_pos_iff.mpr hi
  obtain ⟨n,hn⟩ := exists_nat_gt ((C / ‖v i‖)^2)
  refine ⟨FiniteParticles.pure n (filled i n), (norm_pure _ _).trans (filled_norm _ _), ?_⟩
  have h : C < root n * ‖v i‖ := by
    rw [← div_lt_iff₀ hp]
    have hr := positive n
    nlinarith [FockSteps.square n]
  exact (h.trans_le (grows v i n)).trans_le (in_sum v n (filled i n))

end
end FromAxioms.BoseGrowth
