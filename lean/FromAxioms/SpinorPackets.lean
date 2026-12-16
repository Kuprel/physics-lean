import FromAxioms.MassiveSpinors

/-!
# Square-integrable spinor profiles on the massive shell

The extra coordinate y in (0,1) is the azimuth divided by 2π. Keep it
until after the spin sum. The positive energy moment controls every
component of both on-shell polarizations after imaginary-time splitting.
-/
namespace FromAxioms.SpinorPackets
noncomputable section
open SpinOrbit (triangle triangular_formula)
open MeasureTheory Set Matrix SpinFrame Wigner SpectralBoost MassiveModes MassiveSpinors
open scoped ComplexConjugate InnerProductSpace

abbrev Point := Mom × ℝ
abbrev angleMeasure : Measure ℝ := volume.restrict (Ioo 0 1)
abbrev μ (m : ℝ) : Measure Point := (volume.restrict (region m)).prod angleMeasure
abbrev H (m : ℝ) := Fin 2 → Lp ℂ 2 (μ m)

def angle (x : Point) := 2 * Real.pi * x.2

theorem supported (m : ℝ) : ∀ᵐ x ∂μ m, x.1 ∈ region m :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (isOpen_region m).measurableSet)

def frame (m : ℝ) (x : Point) : Mat :=
  let v := momentum m (angle x) x.1
  let r := Real.sqrt ((v 0 + v 3)/m)
  let z := (v 1 : ℂ) + v 2 * Complex.I
  !![(r:ℂ), 0; z / (r * m), (r:ℂ)⁻¹]

variable {m ε : ℝ} {x : Point}

theorem represents (hm : 0 < m) (hx : x.1 ∈ region m) :
    ∃ B : Spinor, B • rest hm = shell hx (angle x) ∧ mat B = frame m x := by
  have hp : 0 < (shell hx (angle x)).momentum 0 + (shell hx (angle x)).momentum 3 := by
    simp [shell,momentum,energy]
    linarith [hx.1]
  obtain ⟨B,hB,e⟩ := triangular_formula (rest hm) _ rfl rfl
    (by simpa [rest] using hm) hp
  refine ⟨B,hB,?_⟩
  rw [e]
  simp [triangle, frame, rest, shell]

theorem row_bound (hm : 0 < m) (hx : x.1 ∈ region m) (b : Bool) (i : Index) (s : Fin 2) :
    ‖pol m (frame m x) b i s‖^2 ≤ 2 * energy x.1 := by
  obtain ⟨B,hB,e⟩ := represents hm hx
  rw [← e]
  apply (Finset.single_le_sum (f := fun j => ‖pol m (mat B) b i j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ s)).trans
  have h := congrArg (fun M : Op => (M i i).re) (spin_sum hB b)
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  rw [h]
  rcases i with i | i <;> fin_cases i <;> cases b <;>
    simp [MassiveSpinors.sum,pack,adjugate_fin_two,shell,momentum,energy] <;>
    linarith [hx.1,hx.2.1]

def coeff (m : ℝ) (b : Bool) (i : Index) (s : Fin 2) (x : Point) : ℂ :=
  let c := pol m (frame m x) b i s
  if b then c else conj c

theorem measurable_coeff (m : ℝ) (b : Bool) (i : Index) (s : Fin 2) :
    Measurable (coeff m b i s) := by
  unfold coeff
  rcases i with i|i <;> cases b <;>
    simp only [pol,dual,Matrix.smul_apply,Bool.false_eq_true,if_true,if_false,
      fromRows_apply_inl,fromRows_apply_inr, Matrix.neg_apply,conjTranspose_apply,
      adjugate_fin_two] <;>
    fin_cases i <;> fin_cases s <;> simp [frame,momentum,energy,angle] <;> fun_prop

def profile (m ε r : ℝ) (b : Bool) (i : Index) (s : Fin 2) (x : Point) :=
  coeff m b i s x * ScalarField.profile ε 0 r x.1

theorem square (ε r : ℝ) (p : Mom) : ‖ScalarField.profile ε 0 r p‖^2 = damp ε p := by
  have h := congrArg norm (ScalarField.overlap ε 0 r 0 r p)
  rw [norm_mul,Complex.norm_conj,← sq,VacuumModes.wave,← Complex.exp_add,Complex.norm_exp] at h
  rw [h,damp,energy]
  congr 1
  simp
  ring

theorem square_integrable (hm : 0 < m) (he : 0 < ε) (r : ℝ) (b : Bool) (i : Index) (s : Fin 2) :
    MemLp (profile m ε r b i s) 2 (μ m) := by
  have hc : Continuous (fun x : Point => ScalarField.profile ε 0 r x.1) := by
    unfold ScalarField.profile VacuumModes.wave
    fun_prop
  have h : AEStronglyMeasurable (profile m ε r b i s) (μ m) :=
    ((measurable_coeff m b i s).mul hc.measurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm h]
  apply (((moment (spectrum m) he).comp_fst angleMeasure).const_mul (2:ℝ)).mono' (by
    simp only [sq]
    exact h.norm.mul h.norm)
  filter_upwards [supported m] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),profile,norm_mul,mul_pow,square,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hb := row_bound hm hx b i s
  cases b <;> simpa [coeff] using hb

def packet (hm : 0 < m) (he : 0 < ε) (r : ℝ) (b : Bool) (i : Index) : H m :=
  fun s => (square_integrable hm he r b i s).toLp _

end
end FromAxioms.SpinorPackets
