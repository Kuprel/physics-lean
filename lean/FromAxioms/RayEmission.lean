import FromAxioms.Gauge

/-!
# Radiation from straight currents in different frames

A localized crossing deposits charge w on a line with constant tangent
p. Evaluate the Fourier transform of that current on the ray t ≥ 0,
with frequency ω and adiabatic damping ω² in the line parameter.
Compute the residue, retaining an arbitrary regular background. No
formula for a soft factor or polarization shift is imposed on the answer.
-/
namespace FromAxioms.RayEmission
open Filter Topology MeasureTheory Gauge Matrix
open HigherSpin (mink soft)
noncomputable section

abbrev Four := Fin 4 → ℂ
abbrev Frame := Matrix (Fin 4) (Fin 4) ℝ

/-- Frames connected to the identity through frames fixing the
carrier momentum. The transverse polarization is compared in the
same helicity convention. -/
def observer (L : Frame) :=
  ∃ path : ℝ → Frame, Continuous path ∧ path 0 = 1 ∧ path 1 = L ∧
    ∀ t, (path t)ᵀ * metric * path t = metric ∧ act (path t) qC = qC ∧
      ∃ c : ℂ, act (path t) pol = pol + c • qC

theorem allowed (a b : ℝ) : observer (shiftFrame a b) := by
  refine ⟨fun t => shiftFrame (t*a) (t*b),?_,by simp [shiftFrame_zero],
    by simp,fun t => ⟨shiftFrame_lorentz _ _,act_shiftFrame_momentum _ _,?_⟩⟩
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [shiftFrame] <;> fun_prop
  · rw [act_shiftFrame_pol,sub_eq_add_neg,← neg_smul]
    exact ⟨_,rfl⟩

def phase (ω : ℝ) (p : Four) :=
  -(ω:ℂ)^2 - Complex.I * ω * mink p qC

/-- The integrand samples the plane wave along the trajectory.
The contraction of the current with the detector is constant. -/
def line (ω : ℝ) (p : Four) (w : ℂ) :=
  (w * mink p pol) * ∫ t : ℝ in Set.Ioi 0, Complex.exp (phase ω p * t)

theorem transform {p : Four} (hr : (mink p qC).im = 0) (w : ℂ)
    {ω : ℝ} (hw : 0 < ω) :
    Complex.I * ω * line ω p w =
      w * mink p pol / ((ω:ℂ) + Complex.I * mink p qC) * Complex.I := by
  have hd : (phase ω p).re < 0 := by
    simp [phase,hr,pow_two]
    nlinarith
  have hne : phase ω p ≠ 0 := fun h => by simp [h] at hd
  have eq : phase ω p = -((ω:ℂ) * (ω + Complex.I * mink p qC)) := by
    unfold phase
    ring
  have hd' : (ω:ℂ) + Complex.I * mink p qC ≠ 0 := fun e => hne (by rw [eq,e]; ring)
  have hc : (ω:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [line,integral_exp_mul_complex_Ioi hd,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,eq]
  field_simp

theorem residue {p : Four} (hr : (mink p qC).im = 0) (hne : mink p qC ≠ 0) (w : ℂ) :
    Tendsto (fun ω : ℝ => Complex.I * ω * line ω p w) (𝓝[>] 0)
      (𝓝 (w * mink p pol / mink p qC)) := by
  have lim : Tendsto (fun ω : ℝ => (ω:ℂ) + Complex.I * mink p qC) (𝓝[>] 0)
      (𝓝 (Complex.I * mink p qC)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (Complex.continuous_ofReal.tendsto 0) (s := Set.Ioi 0)).add_const (Complex.I * mink p qC))
  have hl := ((tendsto_const_nhds (x := w * mink p pol)).div lim
    (mul_ne_zero Complex.I_ne_zero hne)).mul_const Complex.I
  rw [show w * mink p pol / (Complex.I * mink p qC) * Complex.I =
    w * mink p pol / mink p qC by field_simp] at hl
  exact hl.congr' (Eventually.mono self_mem_nhdsWithin fun _ hw => (transform hr w hw).symm)

variable {ι : Type} [Fintype ι]

/-- The tangent may vary between the charged trajectories. The
detector may also receive an arbitrary signal regular at zero frequency. -/
structure Beam (ι : Type) where
  p : ι → Four
  real : ∀ i, (mink (p i) qC).im = 0
  away : ∀ i, mink (p i) qC ≠ 0
  background : Frame → ℝ → ℂ
  regular : ∀ L, ContinuousAt (background L) 0

variable (B : Beam ι) (w : ι → ℂ)

def signal (L : Frame) (ω : ℝ) :=
  Complex.I * ω * ((∑ i, line ω (act L (B.p i)) (w i)) + B.background L ω)

theorem factor (a b : ℝ) :
    Tendsto (signal B w (shiftFrame a b)) (𝓝[>] 0)
      (𝓝 (soft 1 w B.p qC (pol + ((a:ℂ) + (b:ℂ)*Complex.I) • qC))) := by
  rw [← shifted_frame_eq_shifted_pol (soft 1 w) (soft_covariant 1 w)]
  have eq (i : ι) : mink (act (shiftFrame a b) (B.p i)) qC = mink (B.p i) qC := by
    simpa only [act_shiftFrame_momentum] using mink_act_shiftFrame a b (B.p i) qC
  have lim (i : ι) := residue (p := act (shiftFrame a b) (B.p i))
    (by rw [eq]; exact B.real i) (by rw [eq]; exact B.away i) (w i)
  have h₁ := tendsto_finsetSum Finset.univ fun i _ => lim i
  have hz : Tendsto (fun ω : ℝ => Complex.I * ω) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((Complex.continuous_ofReal.tendsto 0).const_mul Complex.I) (s := Set.Ioi 0)
  have h₂ := hz.mul (tendsto_nhdsWithin_of_tendsto_nhds
    (B.regular (shiftFrame a b)).tendsto)
  unfold signal
  simpa only [mul_add,Finset.mul_sum,soft,pow_one,zero_mul,add_zero] using h₁.add h₂

theorem rest :
    Tendsto (signal B w 1) (𝓝[>] 0) (𝓝 (soft 1 w B.p qC pol)) := by
  simpa only [shiftFrame_zero,Complex.ofReal_zero,zero_mul,add_zero,zero_smul] using
    factor B w 0 0

end
end FromAxioms.RayEmission
