import FromAxioms.EntropySlope

/-!
# Relative entropy under translation of a cut

Work on the real Hilbert space underlying the vacuum representation.
For a trial operator X the two data are x = XΩ and B = X*. The
resolvent quadratic form is the supremum of

    2⟨x,ψ⟩ - λ‖x‖² - ‖Bψ‖².

Its increase under inclusion gives the relative entropy drop.
The logarithm identity is tested against the translation velocity,
orthogonal to ψ. The normalization identity is the weak matrix
element of the integral of XX* for the optimizing operators.
See Hollands and Longo, "A New Proof of the QNEC", sections 2 and 4.
-/
namespace FromAxioms.CutEntropy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

abbrev Param := Ioi (0:ℝ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Trial (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  x : H
  B : H →L[ℝ] H

def Trial.score (T : Trial H) (v : H) (r : Param) :=
  2*⟪T.x,v⟫ - (r:ℝ)*‖T.x‖^2 - ‖T.B v‖^2

theorem Trial.diff (T : Trial H) {ψ : ℝ → H} {v : H} (hd : HasDerivAt ψ v 0) (r : Param) :
    HasDerivAt (fun t => T.score (ψ t) r)
      (2*⟪T.x,v⟫ - 2*⟪T.B (ψ 0),T.B v⟫) 0 := by
  have h := ((((hasDerivAt_const (0:ℝ) T.x).inner ℝ hd).const_mul 2).sub_const
    ((r:ℝ)*‖T.x‖^2)).sub ((T.B.hasFDerivAt.comp_hasDerivAt 0 hd).norm_sq)
  simpa [score,Function.comp_def] using! h

/-- R is the resolvent expectation at spectral parameter r.
All the identities here are about a single translated vector.
The entropy need only be differentiable from the shrinking side. -/
structure Resolvent (μ : Measure Param) (ψ : ℝ → H) (v L : H) (D : ℝ → ℝ) where
  trials : Set (Trial H)
  R : ℝ → Param → ℝ
  value : ∀ t r, IsLUB ((fun T : Trial H => T.score (ψ t) r) '' trials) (R t r)
  embed : ∀ t, 0 ≤ t → ∀ T ∈ trials, ∃ U ∈ trials,
    ∀ r, U.score (ψ t) r = T.score (ψ 0) r
  X : Param → Trial H
  admissible : ∀ r, X r ∈ trials
  opt : ∀ r, (X r).score (ψ 0) r = R 0 r
  finite : ∀ t, 0 ≤ t → Integrable (fun r => R t r - R 0 r) μ
  drop : ∀ t, 0 ≤ t → (∫ r, R t r - R 0 r ∂μ) = D 0 - D t
  smooth : HasDerivAt ψ v 0
  log_int : Integrable (fun r => ⟪(X r).x,v⟫) μ
  log : (∫ r, ⟪(X r).x,v⟫ ∂μ) = -⟪L,v⟫
  norm_int : Integrable (fun r => ⟪(X r).B (ψ 0),(X r).B v⟫) μ
  resolution : (∫ r, ⟪(X r).B (ψ 0),(X r).B v⟫ ∂μ) = ⟪ψ 0,v⟫

namespace Resolvent
variable {μ : Measure Param} {ψ : ℝ → H} {v L : H} {D : ℝ → ℝ}
    (R : Resolvent μ ψ v L D)

theorem test (t : ℝ) (r : Param) (T : Trial H) (h : T ∈ R.trials) :
    T.score (ψ t) r ≤ R.R t r := (R.value t r).1 ⟨T,h,rfl⟩

theorem mono (t : ℝ) (ht : 0 ≤ t) (r : Param) : R.R 0 r ≤ R.R t r := by
  obtain ⟨T,h,e⟩ := R.embed t ht _ (R.admissible r)
  rw [← R.opt,← e]
  exact R.test _ _ _ h

include R in
theorem decrease (t : ℝ) (ht : 0 ≤ t) : D t ≤ D 0 := by
  rw [← sub_nonneg,← R.drop t ht]
  exact integral_nonneg fun r => sub_nonneg.mpr (R.mono t ht r)

include R in
theorem estimate {f : ℝ → ℝ} {l : ℝ} (hd : HasDerivAt f l 0)
    (agree : ∀ t, 0 ≤ t → D 0 - D t = f t - f 0) :
    -2*⟪L,v⟫ - 2*⟪ψ 0,v⟫ ≤ l := by
  let d := fun r => 2*⟪(R.X r).x,v⟫ - 2*⟪(R.X r).B (ψ 0),(R.X r).B v⟫
  have eq : (∫ r, d r ∂μ) = -2*⟪L,v⟫ - 2*⟪ψ 0,v⟫ := by
    unfold d
    rw [integral_sub (R.log_int.const_mul 2) (R.norm_int.const_mul 2),
      integral_const_mul,integral_const_mul,R.log,R.resolution]
    ring
  rw [← eq]
  refine slope (Δ:=fun t r => R.R t r - R.R 0 r)
    ((R.log_int.const_mul 2).sub (R.norm_int.const_mul 2)) ?_ ?_ hd
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have he : 0 ≤ t := le_of_lt ht
    exact ⟨R.finite t he,fun r => sub_nonneg.mpr (R.mono t he r),(R.drop t he).trans (agree t he)⟩
  intro r
  refine ⟨_,(R.X r).diff R.smooth r,?_⟩
  filter_upwards with t
  rw [R.opt]
  exact sub_le_sub (R.test t r (R.X r) (R.admissible r)) le_rfl
end Resolvent
end
end FromAxioms.CutEntropy
