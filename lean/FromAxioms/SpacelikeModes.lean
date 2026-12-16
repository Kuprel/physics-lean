import FromAxioms.SpinorPackets

/-!
# Transport from the equal-time axis

Every spacelike displacement is the transform of the positive third
axis by a proper, time-preserving frame with a spin lift. Relate the
profiles actually used in the two field operators to the transformed
plane waves. Imaginary-time damping is measured in the adapted frame.
-/
namespace FromAxioms.SpacelikeModes
noncomputable section
open SpinFrame hiding interval
open Matrix SpinStatistics MassiveModes MassiveSpinors SpectralBoost
open scoped ComplexConjugate

theorem lift (P : Frame) (h : IsFrameChange P) (hd : IsProper P) (ht : KeepsTime P) :
    ∃ A : Spinor, matrix A = P := by
  let g : Helicity.properFrames := ⟨Wigner.mkFrame P h (zero_lt_one.trans_le ht),hd⟩
  obtain ⟨A,e⟩ := SpinLift.onto g
  exact ⟨A, congrArg (fun k : Helicity.properFrames => Wigner.toMatrix k.1) e⟩

private theorem align_left (x : Four) (hx : 0 < interval x) (hz : x 3 ≤ 0) :
    ∃ A : Spinor, matrix A *ᵥ axis (Real.sqrt (interval x)) = x := by
  let r := Real.sqrt (interval x)
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hs : r^2 = interval x := Real.sq_sqrt hx.le
  let u := x - axis r
  let w : Four := ![0,1,0,0]
  have hw : interval w ≠ 0 := by simp [w,interval]
  have hu : interval u = 2 * interval x - 2*r*x 3 := by
    unfold interval at hs ⊢
    simp only [u,Pi.sub_apply]
    change -(x 0 - 0)^2 + (x 1 - 0)^2 + (x 2 - 0)^2 + (x 3 - r)^2 = _
    linarith
  have hp : 0 < interval u := by rw [hu]; nlinarith
  have he : 2 * mink u (axis r) = -interval u := by
    rw [hu]
    change 2 * (-((x 0 - 0)*0) + (x 1 - 0)*0 + (x 2 - 0)*0 + (x 3 - r)*r) = _
    linarith
  have ht : KeepsTime (mirror u * mirror w) := by
    have e : (mirror u * mirror w) 0 0 = 1 + 2 * (u 0)^2 / interval u := by
      rw [Matrix.mul_apply]
      simp [mirror,eta_mulVec,w,Fin.sum_univ_four]
      ring
    unfold KeepsTime
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have hd : IsProper (mirror u * mirror w) := by
    rw [IsProper,det_mul,mirror_det _ hp.ne',mirror_det _ hw]; norm_num
  have hl := Wigner.IsFrame.mul (mirror_lorentz u hp.ne') (mirror_lorentz w hw)
  obtain ⟨A,eA⟩ := lift _ hl hd ht
  refine ⟨A,?_⟩
  change matrix A *ᵥ axis r = x
  have ew : mink w (axis r) = 0 := by simp [w,axis,mink]
  rw [eA,← mulVec_mulVec,mirror_mulVec w,ew,mul_zero,zero_div,zero_smul,sub_zero,
    mirror_mulVec,he,neg_div,div_self hp.ne',neg_one_smul,sub_neg_eq_add]
  unfold u
  abel

theorem align (x : Four) (hx : 0 < interval x) :
    ∃ A : Spinor, matrix A *ᵥ axis (Real.sqrt (interval x)) = x := by
  rcases le_total (x 3) 0 with hz|hz
  · exact align_left x hx hz
  obtain ⟨A,hA⟩ := align_left (-x) (by simpa [interval_neg] using hx) (by simpa using hz)
  rw [interval_neg] at hA
  obtain ⟨P,h,hd,ht,he⟩ := spacelike_can_be_reversed x hx
  obtain ⟨B,rfl⟩ := lift P h hd ht
  exact ⟨B*A,by rw [matrix_mul,← mulVec_mulVec,hA,mulVec_neg,he,neg_neg]⟩


variable {m : ℝ} {p : Mom}

theorem scalar_profile (hp : p ∈ region m) (ε r θ : ℝ) :
    ScalarField.profile ε 0 r p =
      (damp (ε/2) p : ℂ) * SpinWave.phase (axis r) (shell hp θ) := by
  rw [ScalarField.profile, VacuumModes.wave, shell_phase, damp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold energy
  push_cast
  linear_combination ((ε:ℂ)*p.1/2 + ε*p.2/2) * Complex.I_sq

theorem scalar (x : Four) (hx : 0 < interval x) :
    ∃ A : Spinor, ∀ (p : Mom) (hp : p ∈ region m) (ε θ : ℝ),
      ScalarField.profile ε 0 (Real.sqrt (interval x)) p =
        (damp (ε/2) p : ℂ) * SpinWave.phase x (A • shell hp θ) := by
  obtain ⟨A,hA⟩ := align x hx
  refine ⟨A,fun p hp ε θ => ?_⟩
  rw [scalar_profile hp ε _ θ, ← scalar_covariant A (shell hp θ), hA]

open SpinorPackets

/-- The annihilator is conjugate linear in its profile. The creator is
linear. Thus the field at −r uses opposite signs of the plane wave. -/
def amplitude (m ε r : ℝ) (b : Bool) (y : Point) : Columns :=
  Matrix.of fun i s => if b then profile m ε r b i s y else conj (profile m ε r b i s y)

theorem reverse_phase (p : Wigner.Shell m) (x : Four) :
    SpinWave.phase (-x) p = conj (SpinWave.phase x p) := by
  rw [SpinWave.phase,SpinWave.phase,mulVec_neg,dotProduct_neg,← Complex.exp_conj]
  simp

theorem amplitude_eq {y : Point} (hy : y.1 ∈ region m)
    {B : Spinor} (e : mat B = frame m y) (ε r : ℝ) (b : Bool) :
    amplitude m ε r b y =
      (damp (ε/2) y.1 : ℂ) • mode (shell hy (angle y)) B b (-axis r) := by
  ext i s
  cases b <;> simp [amplitude,profile,coeff,mode,e,reverse_phase,scalar_profile hy ε r (angle y)]
    <;> ring

theorem spinor (hm : 0 < m) (x : Four) (hx : 0 < interval x) :
    ∃ A : Spinor, ∀ (y : Point) (hy : y.1 ∈ region m) (C : Spinor),
      C • Wigner.rest hm = A • shell hy (angle y) →
      ∃ U : SpinLittle.SU, ∀ (b : Bool) (ε : ℝ),
        rep (mat A) * amplitude m ε (Real.sqrt (interval x)) b y =
          (damp (ε/2) y.1 : ℂ) • (mode (A • shell hy (angle y)) C b (-x) * U.1) := by
  obtain ⟨A,hA⟩ := align x hx
  refine ⟨A,fun y hy C hc => ?_⟩
  obtain ⟨B,hB,e⟩ := represents hm hy
  obtain ⟨U,hu⟩ := MassiveSpinors.covariance hB A C hc
  refine ⟨U,fun b ε => ?_⟩
  rw [amplitude_eq hy e, Matrix.mul_smul,hu,mulVec_neg,hA]

end
end FromAxioms.SpacelikeModes
