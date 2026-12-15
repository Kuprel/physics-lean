import FromAxioms.SpinFrame

/-!
# Reaching the massive shell and the light cone with spinors

A triangular matrix changes the first column of the Hermitian momentum
matrix to any prescribed column with a positive top entry. The determinant
then fixes the remaining entry. A half turn covers the omitted direction
of the light cone. The two charts give the orbit result for both masses.
-/

namespace FromAxioms.SpinOrbit
open SpinFrame Wigner Matrix
open Complex (I)
noncomputable section

instance action (m : ℝ) : MulAction Spinor (Shell m) :=
  MulAction.compHom _ (Helicity.properFrames.subtype.comp project)

variable {m : ℝ}

theorem momentum (A : Spinor) (p : Shell m) :
    (A • p).momentum = matrix A *ᵥ p.momentum := rfl

theorem transform (A : Spinor) (p : Shell m) :
    pack (A • p).momentum = mat A * pack p.momentum * (mat A)ᴴ :=
  covariance A p.momentum

/-- The first column determines a point of the shell away from the
negative z ray of the null cone. -/
theorem column_ext {p q : Shell m}
    (pos : 0 < q.momentum 0 + q.momentum 3)
    (a : pack p.momentum 0 0 = pack q.momentum 0 0)
    (b : pack p.momentum 1 0 = pack q.momentum 1 0) : p = q := by
  have d := congrArg Complex.re a
  have x := congrArg Complex.re b
  have y := congrArg Complex.im b
  simp [pack] at d x y
  have e := p.on_shell.trans q.on_shell.symm
  rw [Wigner.interval,x,y,Wigner.interval] at e
  have t : p.momentum 0 - p.momentum 3 = q.momentum 0 - q.momentum 3 := by
    apply mul_left_cancel₀ pos.ne'
    rw [← d]
    linear_combination -e - (q.momentum 0 - q.momentum 3) * d
  apply Shell.ext
  ext i
  fin_cases i
  · change p.momentum 0 = q.momentum 0
    linarith
  · exact x
  · exact y
  · change p.momentum 3 = q.momentum 3
    linarith

/-- The open chart t+z>0. The initial vector is along the time and z axes. -/
theorem triangular (k p : Shell m)
    (hx : k.momentum 1 = 0) (hy : k.momentum 2 = 0)
    (hs : 0 < k.momentum 0 + k.momentum 3) (hp : 0 < p.momentum 0 + p.momentum 3) :
    ∃ A : Spinor, A • k = p := by
  let s := k.momentum 0 + k.momentum 3
  let r := Real.sqrt ((p.momentum 0 + p.momentum 3)/s)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hp hs)
  have hr2 : r ^ 2 * s = p.momentum 0 + p.momentum 3 := by
    rw [show r ^ 2 = _ from Real.sq_sqrt (div_pos hp hs).le, div_mul_cancel₀ _ hs.ne']
  let z := (p.momentum 1 : ℂ) + p.momentum 2 * I
  have nz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ns : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let A : Spinor := ⟨!![(r:ℂ), 0; z / (r * s), (r:ℂ)⁻¹], by simp [det_fin_two, nz]⟩
  refine ⟨A,column_ext hp ?_ ?_⟩
  · rw [transform]
    simp [A,mat,pack,Matrix.mul_apply,Fin.sum_univ_two,hx,hy]
    have h := congrArg Complex.ofReal hr2
    unfold s at h
    push_cast at h
    linear_combination h
  · rw [transform]
    simp [A,mat,pack,Matrix.mul_apply,Fin.sum_univ_two,hx,hy,← Complex.ofReal_add]
    change z / (r * s) * (s:ℂ) * r = z
    field_simp

def flip : Spinor := ⟨!![0,-1;1,0], by simp [det_fin_two]⟩

theorem flip_chart (p : Shell m) :
    (flip • p).momentum 0 + (flip • p).momentum 3 = p.momentum 0 - p.momentum 3 := by
  have h := congrArg (fun X : Mat => (X 0 0).re) (transform flip p)
  simpa [flip,mat,pack,Matrix.mul_apply,Fin.sum_univ_two] using h

theorem reach (k p : Shell m)
    (hx : k.momentum 1 = 0) (hy : k.momentum 2 = 0)
    (hs : 0 < k.momentum 0 + k.momentum 3) : ∃ A : Spinor, A • k = p := by
  by_cases h : 0 < p.momentum 0 + p.momentum 3
  · exact triangular k p hx hy hs h
  have hp : 0 < (flip • p).momentum 0 + (flip • p).momentum 3 := by
    rw [flip_chart]
    linarith [p.energy_pos]
  obtain ⟨A,hA⟩ := triangular k _ hx hy hs hp
  exact ⟨flip⁻¹ * A, by rw [mul_smul,hA,inv_smul_smul]⟩

theorem massive (hm : 0 < m) (p : Shell m) : ∃ A : Spinor, A • rest hm = p :=
  reach _ _ rfl rfl (by simpa [rest] using hm)

theorem massless (p : Shell 0) : ∃ A : Spinor, A • lightRay = p :=
  reach _ _ rfl rfl (by change (0:ℝ) < 1 + 1; norm_num)

/-- Normalize a choice of representatives to be the identity at the
reference momentum. This is a choice of sets, with no continuity claim. -/
def representatives (k : Shell m) (h : ∀ p, ∃ A : Spinor, A • k = p) (p : Shell m) : Spinor :=
  (h p).choose * (h k).choose⁻¹

theorem at_base (k : Shell m) (h : ∀ p, ∃ A : Spinor, A • k = p) :
    representatives k h k = 1 := mul_inv_cancel _

theorem carries (k : Shell m) (h : ∀ p, ∃ A : Spinor, A • k = p) (p : Shell m) :
    representatives k h p • k = p := by
  rw [representatives,mul_smul,inv_smul_eq_iff.mpr (h k).choose_spec.symm]
  exact (h p).choose_spec

end
end FromAxioms.SpinOrbit
