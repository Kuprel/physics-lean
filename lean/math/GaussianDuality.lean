import math.GaussianSource
import math.WightmanDictionary

/-!
# Two-pulse comparison of Gaussian fields

There is no assumed equality of generating functionals. For independently
specified Gaussian systems with a common action of time on the labels, a
test using two strengths per ordered pair of labels suffices. Its conclusion
includes all finite ordered sources with arbitrary complex amplitudes.
-/

namespace Theory.OrderedPairings
noncomputable section
open FreeField FieldGraph CyclicDictionary HamiltonianDictionary

variable {H K T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {v : List T → H} {w : List T → K} {j : T → T} {F : Stone.Flow H} {G : Stone.Flow K}
    {B C : T → T → ℂ}

/-- Matching two-point functions suffices, even when they are not symmetric. -/
theorem gaussian_duality (h : Core v j) (g : Core w j)
    (a : value v = wick B) (b : value w = wick C)
    (τ : ℝ → List T → List T) (u : ∀ t l, F.U t (v l) = v (τ t l))
    (p : ∀ t l, G.U t (w l) = w (τ t l)) :
    Duality (v []) (w []) (action F) (action G) (probe v) (probe w)
      (functional B) (functional C) ↔ B = C := by
  rw [field_duality h g τ u p (generates a) (generates b),a,b]
  refine ⟨fun e => ?_,by rintro rfl l; rfl⟩
  funext x y
  exact (wick_two B x y).symm.trans ((e [x,y]).trans (wick_two C x y))

theorem two_strengths (h : Core v j) (g : Core w j)
    (a : value v = wick B) (b : value w = wick C)
    (τ : ℝ → List T → List T) (u : ∀ t l, F.U t (v l) = v (τ t l))
    (p : ∀ t l, G.U t (w l) = w (τ t l)) :
    Duality (v []) (w []) (action F) (action G) (probe v) (probe w)
      (functional B) (functional C) ↔
      ∀ x y, functional B (pulses x y (Real.sqrt 2)) = functional C (pulses x y (Real.sqrt 2)) ∧
        functional B (pulses x y 1) = functional C (pulses x y 1) := by
  rw [gaussian_duality h g a b τ u p]
  exact (detect (Real.sqrt_nonneg 2) zero_le_one (by simpa using irrational_sqrt_two)).symm

section Dense
open WightmanDomain WightmanDictionary GramCompletion WightmanSchwartz
open scoped InnerProductSpace
variable {u v : Moments Test} {M : Model u.core} {N : Model v.core}
    {L : Type*} [Group L] [TopologicalSpace L] [MulAction L Test] [ContinuousSMul L Test]
    {P Q : Test → Test → ℂ}

/-- For continuous Gaussian Wightman data, testing both strengths on a
dense set of pairs gives the closed fields, the time evolution and the
convergent normalized source functional. -/
theorem dense_two_strengths (h : Distributions u) (k : Distributions v)
    (U : Motion M L) (V : Motion N L) (γ : Multiplicative ℝ →* L)
    (c : Continuous (fun t => γ (Multiplicative.ofAdd t)))
    (a : u.W = wick P) (b : v.W = wick Q) {D : Type*} {f : D → Test} (d : DenseRange f) :
    Duality (Ω M).val (Ω N).val
      (HamiltonianDictionary.action (dynamics h U γ c))
      (HamiltonianDictionary.action (dynamics k V γ c))
      (probe (states M)) (probe (states N)) (functional P) (functional Q) ↔
    ∀ i j, functional P (pulses (f i) (f j) (Real.sqrt 2)) =
        functional Q (pulses (f i) (f j) (Real.sqrt 2)) ∧
      functional P (pulses (f i) (f j) 1) = functional Q (pulses (f i) (f j) 1) := by
  rw [WightmanDictionary.duality h k U V γ c d
    (generates ((WightmanDictionary.value M).trans a))
    (generates ((WightmanDictionary.value N).trans b))]
  let P' := fun i j => P (f i) (f j)
  let Q' := fun i j => Q (f i) (f j)
  have calcP (R : Test → Test → ℂ) (i j : D) {t : ℝ} (ht : 0 ≤ t) :
      functional R (pulses (f i) (f j) t) =
        functional (fun i j => R (f i) (f j)) (pulses i j t) := by
    rw [two_pulses _ _ _ ht,two_pulses _ _ _ ht]
    rfl
  simp_rw [calcP _ _ _ (Real.sqrt_nonneg 2),calcP _ _ _ zero_le_one]
  rw [detect (Real.sqrt_nonneg 2) zero_le_one (by simpa using irrational_sqrt_two)]
  simp_rw [a,b,wick_map]
  change (∀ l, wick P' l = wick Q' l) ↔ P' = Q'
  refine ⟨fun e => ?_,fun e l => by rw [e]⟩
  funext x y
  exact (wick_two P' x y).symm.trans ((e [x,y]).trans (wick_two Q' x y))

end Dense
end
end Theory.OrderedPairings
