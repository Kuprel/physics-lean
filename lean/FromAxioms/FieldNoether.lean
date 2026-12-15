import FromAxioms.FieldEuler

/-!
# Translation and internal Noether currents

There is no explicit spacetime argument in L. The variation under
translation therefore equals a derivative of L itself. Internal linear
symmetries are specified at finite parameter values, and their invariance
is differentiated here. Both identities hold off shell with an explicit
Euler–Lagrange term.
-/
namespace FromAxioms.FieldNoether

open FieldAction FieldEuler
open scoped ContDiff
noncomputable section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Jet n V → ℝ) (u : X n → V)

def shift (j : Fin n) (x : X n) := fderiv ℝ u x (axis j)

/-- The canonical energy-momentum current for translation along j. -/
def stress (j : Fin n) : Current n := fun i =>
  boundary L u (shift u j) i - (if i = j then L ∘ jet u else 0)

def internal (A : V →L[ℝ] V) : Current n := boundary L u (A ∘ u)

/-- The infinitesimal action on the value and every gradient component. -/
def act (R : V →L[ℝ] V) (z : Jet n V) : Jet n V := (R z.1,fun i => R (z.2 i))

variable {L u} (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)

include hu in
theorem shift_smooth (j : Fin n) : ContDiff ℝ ∞ (shift u j) :=
  (hu.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

include hu in
theorem commute (j : Fin n) (x : X n) :
    fderiv ℝ (jet u) x (axis j) = jet (shift u j) x := by
  have d := hu.differentiable (by simp) x
  have d' (i : Fin n) := (shift_smooth hu i).differentiable (by simp) x
  have e := (d.hasFDerivAt.prodMk (hasFDerivAt_pi.mpr (fun i => (d' i).hasFDerivAt))).fderiv
  change fderiv ℝ (jet u) x = _ at e
  rw [e]
  refine Prod.ext rfl ?_
  funext i
  change fderiv ℝ (shift u i) x (axis j) = fderiv ℝ (shift u j) x (axis i)
  have h (k l : Fin n) : fderiv ℝ (shift u k) x (axis l) =
      fderiv ℝ (fderiv ℝ u) x (axis l) (axis k) := by
    have hd := (hu.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiable (by simp) x
    unfold shift
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply]
    simp
  rw [h,h]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) _ _

include hL hu in
theorem translation (j : Fin n) (x : X n) :
    variation L u (shift u j) x = fderiv ℝ (L ∘ jet u) x (axis j) := by
  rw [fderiv_comp x (hL.differentiable (by simp) _) ((smooth_jet hu).differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, commute hu]
  rfl

include hL hu in
theorem stress_smooth (j i : Fin n) : ContDiff ℝ ∞ (stress L u j i) := by
  unfold stress
  apply (boundary_smooth hL hu (shift_smooth hu j) i).sub
  split_ifs
  · exact hL.comp (smooth_jet hu)
  · exact contDiff_const

include hL hu in
theorem stress_identity (j : Fin n) (x : X n) :
    div (stress L u j) x = -euler L u x (shift u j x) := by
  have h (i : Fin n) : fderiv ℝ (stress L u j i) x (axis i) =
      fderiv ℝ (boundary L u (shift u j) i) x (axis i) -
      (if i = j then fderiv ℝ (L ∘ jet u) x (axis j) else 0) := by
    unfold stress
    by_cases hi : i = j
    · subst i
      rw [if_pos rfl, if_pos rfl, fderiv_sub
        ((boundary_smooth hL hu (shift_smooth hu j) j).differentiable (by simp) x)
        ((hL.comp (smooth_jet hu)).differentiable (by simp) x)]
      rfl
    · rw [if_neg hi, if_neg hi, sub_zero, sub_zero]
  unfold div
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    ← translation hL hu j x, local_identity hL hu (shift_smooth hu j) x, div]
  abel

/-- Any differentiable family of internal transformations preserving L,
including a one-parameter group of rotations of the field components. -/
structure Symmetry (L : Jet n V → ℝ) (A : V →L[ℝ] V) where
  R : ℝ → V →L[ℝ] V
  start : R 0 = ContinuousLinearMap.id ℝ V
  velocity : HasDerivAt R A 0
  preserves : ∀ t z, L (act (R t) z) = L z

variable {A : V →L[ℝ] V}

include hL hu in
theorem invariant (S : Symmetry L A) (x : X n) : variation L u (A ∘ u) x = 0 := by
  let z := jet u x
  have dz (v : V) : HasDerivAt (fun t => S.R t v) (A v) 0 := by
    simpa using S.velocity.clm_apply (hasDerivAt_const (0:ℝ) v)
  have d : HasDerivAt (fun t => act (S.R t) z) (act A z) 0 :=
    (dz z.1).prodMk (hasDerivAt_pi.mpr fun i => dz (z.2 i))
  have k := ((hL.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 d)
  have h0 : act (S.R 0) z = z := by rw [S.start]; rfl
  have he : jet (A ∘ u) x = act A z := by
    rw [jet, fderiv_comp x A.differentiableAt (hu.differentiable (by simp) x), A.fderiv]
    rfl
  rw [variation, he]
  rw [h0] at k
  exact k.unique (by
    have hf : (L ∘ (fun t => act (S.R t) z)) = (fun _ : ℝ => L z) := funext fun t => S.preserves t z
    rw [hf]
    exact hasDerivAt_const _ _)

include hL hu in
theorem internal_smooth (A : V →L[ℝ] V) (i : Fin n) :
    ContDiff ℝ ∞ (internal L u A i) :=
  boundary_smooth hL hu (A.contDiff.comp hu) i

include hL hu in
theorem rotation_identity (S : Symmetry L A) (x : X n) :
    div (internal L u A) x = -euler L u x (A (u x)) := by
  have e := local_identity hL hu (A.contDiff.comp hu) x
  rw [invariant hL hu S, Function.comp_apply] at e
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e.symm)

include hL hu in
theorem conserved (s : Stationary L u) (S : Symmetry L A) :
    (∀ j x, div (stress L u j) x = 0) ∧ (∀ x, div (internal L u A) x = 0) := by
  have e := (stationary_iff hL hu).mp s
  constructor
  · intro j x
    rw [stress_identity hL hu, e, zero_apply, neg_zero]
  · intro x
    rw [rotation_identity hL hu S, e, zero_apply, neg_zero]

end
end FromAxioms.FieldNoether
