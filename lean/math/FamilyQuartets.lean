import math.YukawaRealization
import math.QuarkPhase

/-!
# The unitary quartet obstruction in dimensions below three and its sharpness
-/
namespace Theory.FamilyMixing
noncomputable section
open Matrix YukawaSpectrum MassRephasing QuarkPhase
open scoped ComplexConjugate ComplexOrder

variable {n : ℕ}

/-- The observable constructed from four entries, with repeated indices allowed. -/
def invariant (V : Mat n) (i k j l : Fin n) :=
  V i j * V k l * star (V i l * V k j)

def violates (V : Mat n) := ∃ i k j l, (invariant V i k j l).im ≠ 0

theorem cross (V : Mat n) (i k j l : Fin n) :
    invariant V i k j l = (V i j * star (V k j)) * star (V i l * star (V k l)) := by
  simp only [invariant,star_mul,star_star]
  ring

theorem no_quartet {V : Mat n} (hu : Vᴴ * V = 1) (hn : n ≤ 2) (i k j l : Fin n) :
    (invariant V i k j l).im = 0 := by
  rw [cross]
  by_cases hik : i = k
  · subst k
    simp [Complex.mul_conj]
  by_cases hjl : j = l
  · subst l
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have h := congrArg (fun A : Mat n => A i k) (mul_eq_one_comm.mp hu)
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_ne hik] at h
  rw [Fintype.sum_eq_add j l hjl (by intro m hm; omega)] at h
  rw [eq_neg_of_add_eq_zero_left h, neg_mul, Complex.star_def, Complex.mul_conj]
  simp

theorem three_needed {V : Mat n} (hu : Vᴴ * V = 1) (h : violates V) : 3 ≤ n := by
  obtain ⟨i,k,j,l,h⟩ := h
  by_contra hn
  exact h (no_quartet hu (by omega) i k j l)

theorem example_value : (invariant exampleMatrix 0 1 0 1).im = -2/27 := by
  rw [← QuarkPhase.physical.2.1]
  unfold invariant quartet
  rw [star_mul]
  congr 1
  ring

theorem example_violates : violates exampleMatrix :=
  ⟨0,1,0,1,by rw [example_value]; norm_num⟩

/-- The other families can be spectators. -/
def extra (m : ℕ) : Mat (3+m) :=
  let W : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) ℂ := fromBlocks exampleMatrix 0 0 1
  reindex finSumFinEquiv finSumFinEquiv W

theorem extra_unitary (m : ℕ) : (extra m)ᴴ * extra m = 1 := by
  unfold extra
  dsimp only
  rw [conjTranspose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv,
    fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [QuarkPhase.physical.1, fromBlocks_one, submatrix_one_equiv]

theorem extra_corner (m : ℕ) (i j : Fin 3) :
    extra m (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = exampleMatrix i j := by
  simp [extra, reindex_apply]

theorem extra_violates (m : ℕ) : violates (extra m) := by
  let f : Fin 3 → Fin (3+m) := fun i => finSumFinEquiv (.inl i)
  obtain ⟨i,k,j,l,h⟩ := example_violates
  refine ⟨f i,f k, f j,f l,?_⟩
  simpa only [f, invariant, extra_corner] using h
theorem rephasing {p q : Fin n → ℂ} (hp : Phases p) (hq : Phases q)
    (V : Mat n) (i k j l : Fin n) :
    invariant (change V p q) i k j l = invariant V i k j l := by
  calc
    _ = invariant V i k j l * (p i * star (p i)) * (p k * star (p k)) *
        (q j * star (q j)) * (q l * star (q l)) := by
      simp only [invariant, entry, star_mul]
      ring
    _ = _ := by rw [cancel (hp i), cancel (hp k), cancel (hq j), cancel (hq l)]; ring

theorem basis_independent (u d : Sector n) (u' : BasisPair u.Y) (d' : BasisPair d.Y) :
    invariant (mixing u' d') = invariant (mixing u.bases d.bases) := by
  obtain ⟨p,q,hp,hq,h⟩ := exhaustive u.bases u' d.bases d'
    (simple_squared u.simple) (simple_squared d.simple)
  rw [h]
  funext i k j l
  exact rephasing hp hq _ i k j l

theorem conjugation_obstruction {V : Mat n} (h : violates V) {p q : Fin n → ℂ}
    (hp : Phases p) (hq : Phases q) : change V p q ≠ V.map star := by
  rintro e
  obtain ⟨i,k,j,l,h⟩ := h
  have m := rephasing hp hq V i k j l
  rw [e] at m
  have f : star (invariant V i k j l) = invariant V i k j l := by
    refine Eq.trans ?_ m
    simp only [invariant, Matrix.map_apply, star_mul, star_star]
    ring
  have s := congrArg Complex.im f
  rw [Complex.star_def, Complex.conj_im] at s
  exact h (by linarith)


end
end Theory.FamilyMixing
