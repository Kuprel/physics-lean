import FromAxioms.HarmonicGauge

/-!
# Propagation of the harmonic constraint

Keep time continuous and Fourier transform only space. Each frequency,
including zero, has an arbitrary smooth complex time profile. Conservation
and the reduced equation suffice once both Cauchy data of the constraint
vanish on one time slice.
-/
namespace FromAxioms.GaugePropagation
noncomputable section
open HarmonicGauge
open scoped ContDiff

def profiles : Submodule ℝ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by exact (contDiff_const (c := (0 : ℂ)) : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)))
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' := by
    intro c f hf
    exact (show ContDiff ℝ ∞ f from hf).const_smul c

abbrev Profile := ↥profiles

theorem smooth (f : Profile) : ContDiff ℝ ∞ (f : ℝ → ℂ) := f.property
theorem diff (f : Profile) (t : ℝ) : DifferentiableAt ℝ (f : ℝ → ℂ) t :=
  (contDiff_infty_iff_deriv.mp (smooth f)).1 t

def time : Module.End ℝ Profile where
  toFun f := ⟨deriv f.val, (contDiff_infty_iff_deriv.mp (smooth f)).2⟩
  map_add' f g := by
    ext t : 2
    exact deriv_add (diff f t) (diff g t)
  map_smul' c f := by
    ext t : 2
    exact deriv_const_smul c (diff f t)

def space (p : ℝ) : Module.End ℝ Profile where
  toFun f := ⟨fun t => Complex.I * p * f.val t, contDiff_const.mul (smooth f)⟩
  map_add' f g := by
    ext t : 2
    exact mul_add _ _ _
  map_smul' c f := by
    ext t : 2
    exact (mul_smul_comm c (Complex.I * p) (f.val t))

def partials (k : Fin 3 → ℝ) : Index → Module.End ℝ Profile := Fin.cases time (fun i => space (k i))

theorem mixed (p : ℝ) (f : Profile) : time (space p f) = space p (time f) := by
  ext t : 2
  exact deriv_const_mul _ (diff f t)

theorem commute (k : Fin 3 → ℝ) : Commutes (partials k) := by
  intro i j f
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact mixed _ _
  · exact (mixed _ _).symm
  · ext t : 2
    exact mul_left_comm _ _ _

def freq (k : Fin 3 → ℝ) := Real.sqrt (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)

theorem dval (f : Profile) (t : ℝ) : HasDerivAt f.val ((time f).val t) t := by
  exact (diff f t).hasDerivAt

theorem oscillator {k : Fin 3 → ℝ} {f : Profile} (hw : box (partials k) f = 0)
    (t : ℝ) : (time (time f)).val t = -(freq k : ℂ) ^ 2 * f.val t := by
  have hs : (freq k : ℂ) ^ 2 = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2))
  rw [wave, Fin.sum_univ_four, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2, Forces.sgn_3,
    neg_smul, one_smul, one_smul, one_smul, one_smul] at hw
  have h := congrFun (congrArg Subtype.val hw) t
  let I := Complex.I
  change -(time (time f)).val t + I * k 0 * (I * k 0 * f.val t) +
    I * k 1 * (I * k 1 * f.val t) + I * k 2 * (I * k 2 * f.val t) = 0 at h
  rw [hs]
  have hi : I ^ 2 = -1 := Complex.I_sq
  linear_combination -h + ((k 0 : ℂ)^2 + (k 1 : ℂ)^2 + (k 2 : ℂ)^2) * f.val t * hi

/-- The integrating factor also works at frequency zero. -/
theorem first_order {y : ℝ → ℂ} (z : ℂ) (hy : ∀ t, HasDerivAt y (z * y t) t)
    {s : ℝ} (hz : y s = 0) (t : ℝ) : y t = 0 := by
  let g (u : ℝ) := y u * Complex.exp (-z * u)
  have hd (u : ℝ) : HasDerivAt g 0 u := by
    have he := (((hasDerivAt_id' u).ofReal_comp).const_mul (-z)).cexp
    convert (hy u).mul he using 1 <;> try rfl
    push_cast
    ring
  have h := is_const_of_deriv_eq_zero (f := g) (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t s
  simp only [g, hz, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)

theorem uniqueness {k : Fin 3 → ℝ} {f : Profile} {s : ℝ}
    (hw : box (partials k) f = 0) (hf : f.val s = 0) (hd : (time f).val s = 0) :
    f = 0 := by
  let z := Complex.I * freq k
  let g (t : ℝ) := (time f).val t + z * f.val t
  have he (t : ℝ) : HasDerivAt g (z * g t) t := by
    convert (dval (time f) t).add ((dval f t).const_mul z) using 1 <;> try rfl
    simp only [g, z, oscillator hw]
    linear_combination (freq k : ℂ)^2 * f.val t * Complex.I_sq
  have hg := first_order z he (s := s) (by simp [g, hf, hd])
  ext t : 2
  apply first_order (-z) _ hf t
  intro u
  rw [neg_mul, ← eq_neg_of_add_eq_zero_left (hg u)]
  exact dval f u

/-- Both the harmonic condition and its first time derivative hold at
one time. These are conditions on the initial data for the metric. -/
def Initial (k : Fin 3 → ℝ) (h : Tensor Profile) (s : ℝ) : Prop :=
  ∀ j, let c := constraint (partials k) h j
       c.val s = 0 ∧ (time c).val s = 0

theorem propagation {k : Fin 3 → ℝ} {h T : Tensor Profile} {κ s : ℝ}
    (hw : Reduced (partials k) h T κ) (ht : div (partials k) T = 0) (hi : Initial k h s) :
    constraint (partials k) h = 0 := by
  funext j
  exact uniqueness (constraint_wave _ (commute k) hw ht j) (hi j).1 (hi j).2

/-- The ten reduced equations recover the full sourced equations for
every spatial frequency and all times. -/
theorem einstein_of_initial {k : Fin 3 → ℝ} {h T : Tensor Profile} {κ s : ℝ}
    (hs : ∀ i j, h i j = h j i) (hw : Reduced (partials k) h T κ)
    (ht : div (partials k) T = 0) (hi : Initial k h s) :
    einstein (partials k) h = κ • T :=
  (sourced _ (commute k) h T hs (propagation hw ht hi) κ).mpr hw

end
end FromAxioms.GaugePropagation
