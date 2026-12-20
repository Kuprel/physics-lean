import math.TidalProbes

/-!
# The exact number of fixed spatial frequencies

A detector list must have at least m(m+1)/2 entries. The diagonal and
off-diagonal polarizations realize the bound. For a transverse plane the
three frequencies can be (1,0), (0,1), (1,1).
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix

variable {m : ℕ} {ι : Type*}

private def symmetricTable : (Sym2 (Fin m) → ℝ) →ₗ[ℝ] Screen m where
  toFun f := Matrix.of fun i j => f s(i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def samples (w : ι → Probe m) : Screen m →ₗ[ℝ] (ι → ℝ) where
  toFun A := fun i => w i ⬝ᵥ A *ᵥ w i
  map_add' A B := by ext i; simp [add_mulVec, dotProduct_add]
  map_smul' a A := by ext i; simp [smul_mulVec, dotProduct_smul]

theorem Separates.count [Fintype ι] {w : ι → Probe m} (d : Separates (Set.range w)) :
    (m + 1).choose 2 ≤ Fintype.card ι := by
  have inj : Function.Injective ((samples w).comp symmetricTable) := by
    intro x y e
    have hz : samples w (symmetricTable (x - y)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr e
    have sym : (symmetricTable (x - y)).IsSymm := by
      apply IsSymm.ext
      intro i j
      exact congrArg (x - y) Sym2.eq_swap
    have a := d _ sym (by rintro _ ⟨i,rfl⟩; exact congrFun hz i)
    apply sub_eq_zero.mp
    funext k
    induction k using Sym2.inductionOn with
    | _ i j => exact congrArg (fun M : Screen m => M i j) a
  simpa only [Module.finrank_pi, Sym2.card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective inj

def pairProbe (m : ℕ) : Sym2 (Fin m) → Probe m :=
  Sym2.lift ⟨fun i j => Pi.single i 1 + Pi.single j 1, fun _ _ => add_comm _ _⟩

theorem pair_separates (m : ℕ) : Separates (Set.range (pairProbe m)) := by
  intro H hs blind
  have q (i j : Fin m) : H i i + H j i + (H i j + H j j) = 0 := by
    have e := blind _ ⟨s(i,j), rfl⟩
    simpa [pairProbe, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single] using e
  have diag (i : Fin m) : H i i = 0 := by linarith [q i i]
  ext i j
  rw [Matrix.zero_apply]
  linarith [q i j, hs.apply i j, diag i, diag j]

/-- The cardinality is minimal among all lists, with arbitrary lengths
and directions of their frequency vectors. -/
theorem optimal_count [NeZero m] (s : ℝ) :
    IsLeast {k : ℕ | ∃ w : Fin k → Probe m, Identifies s (Set.range w)}
      ((m + 1).choose 2) := by
  constructor
  · let e : Sym2 (Fin m) ≃ Fin ((m + 1).choose 2) := Fintype.equivFinOfCardEq
      (by rw [Sym2.card, Fintype.card_fin])
    refine ⟨pairProbe m ∘ e.symm, (identifies_iff s).mpr ?_⟩
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact pair_separates m
  · rintro k ⟨w,hw⟩
    simpa using ((identifies_iff s).mp hw).count

def three : Fin 3 → Probe 2 := ![![1,0], ![0,1], ![1,1]]

theorem three_separate : Separates (Set.range three) := by
  intro H hs blind
  have a := blind _ ⟨0,rfl⟩
  have b := blind _ ⟨1,rfl⟩
  have c := blind _ ⟨2,rfl⟩
  simp [three, dotProduct, mulVec, Fin.sum_univ_two] at a b c
  ext i j
  rw [Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith [hs.apply 0 1]

theorem two_insufficient (w : Fin 2 → Probe 2) : ¬ Separates (Set.range w) := by
  intro h
  have z := h.count
  norm_num [Nat.choose] at z

end
end Theory.JacobiEvolution
