import FromAxioms.MaxwellPackets

/-!
# Identification of the photon packets with Maxwell plane waves

The azimuth is retained, including the phases of both helicities. At
spacelike separation the time splitting is performed in an adapted
equal-time frame and the field indices are transported with that frame.
-/
namespace FromAxioms.PhotonPolarization
noncomputable section
open Matrix SpinFrame MaxwellModes MaxwellPackets PhotonMoments
open scoped ComplexConjugate

def spinor (x : Point) : Column :=
  ![(Real.sqrt 2 : ℂ) * Real.sqrt x.1.1,
    (Real.sqrt 2 : ℂ) * Real.sqrt x.1.2 * PhotonMoments.harmonic 1 x.2]

theorem angular_phase (x : Point) :
    PhotonMoments.harmonic 1 x.2 =
      (Real.cos (SpinorPackets.angle x) : ℂ) + Real.sin (SpinorPackets.angle x) * Complex.I := by
  rw [← Complex.exp_ofReal_mul_I]
  unfold PhotonMoments.harmonic SpinorPackets.angle
  push_cast
  congr 1
  ring

theorem shell {x : Point} (hx : x.1 ∈ MassiveModes.region 0) :
    pack (MassiveModes.shell hx (SpinorPackets.angle x)).momentum = momentum (spinor x) := by
  have h0 : (Real.sqrt x.1.1 : ℂ)^2 = x.1.1 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hx.1.le]
  have h1 : (Real.sqrt x.1.2 : ℂ)^2 = x.1.2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hx.2.1.le]
  have ht : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : Real.sqrt (4*x.1.1*x.1.2) =
      2 * Real.sqrt x.1.1 * Real.sqrt x.1.2 := by
    rw [Real.sqrt_mul (mul_nonneg (by norm_num) hx.1.le),
      Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
  have hu := pair 1 1 x.2
  rw [sub_self, show PhotonMoments.harmonic 0 x.2 = 1 by simp [PhotonMoments.harmonic]] at hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pack, MassiveModes.shell, MassiveModes.momentum, SpectralBoost.energy,hs,
      momentum, spinor, vecMulVec, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination - (2:ℂ) * h0 - (Real.sqrt x.1.1 : ℂ)^2 * ht
  · rw [angular_phase]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    linear_combination -(Real.sqrt x.1.1 : ℂ) * Real.sqrt x.1.2 *
      ((Real.cos (SpinorPackets.angle x) : ℂ) - Real.sin (SpinorPackets.angle x) * Complex.I) * ht
  · rw [angular_phase]
    linear_combination -(Real.sqrt x.1.1 : ℂ) * Real.sqrt x.1.2 *
      ((Real.cos (SpinorPackets.angle x) : ℂ) + Real.sin (SpinorPackets.angle x) * Complex.I) * ht
  · linear_combination -(Real.sqrt 2 : ℂ)^2 * (Real.sqrt x.1.2 : ℂ)^2 * hu -
      (Real.sqrt x.1.2 : ℂ)^2 * ht - 2 * h1

def assemble (f : Fin 3 → ℂ) : Mat := !![f 0,f 1; f 1,f 2]

theorem strength_eq {x : Point} (hx : x.1 ∈ MassiveModes.region 0) :
    assemble (fun i => coeff true i x) = strength (spinor x) := by
  have ht : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : (Real.sqrt x.1.1 : ℂ)^2 = x.1.1 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hx.1.le]
  have h1 : (Real.sqrt x.1.2 : ℂ)^2 = x.1.2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hx.2.1.le]
  have h2 : PhotonMoments.harmonic 2 x.2 = PhotonMoments.harmonic 1 x.2 ^ 2 := by
    rw [sq, PhotonMoments.harmonic, PhotonMoments.harmonic, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [assemble,coeff,order,show radial 0 x.1 = 2*x.1.1 by rfl,
      show radial 1 x.1 = 2*Real.sqrt x.1.1*Real.sqrt x.1.2 by rfl,
      show radial 2 x.1 = 2*x.1.2 by rfl, strength,spinor,vecMulVec,h2,
      show PhotonMoments.harmonic 0 x.2 = 1 by simp [PhotonMoments.harmonic]] <;>
    ring_nf <;> simp only [ht,h0,h1] <;> ring


theorem conjugate_coeff (x : Point) (i : Fin 3) :
    coeff false i x = conj (coeff true i x) := by
  simp only [coeff,order, Bool.false_eq_true, ↓reduceIte, map_mul, Complex.conj_ofReal, reverse]

theorem polarization (b : Bool) {x : Point} (hx : x.1 ∈ MassiveModes.region 0) :
    assemble (fun i => coeff b i x) =
      strength (if b then spinor x else star (spinor x)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, conjugate_coeff]
    ext i j
    have h := congrArg (fun M : Mat => conj (M i j)) (strength_eq hx)
    fin_cases i <;> fin_cases j <;>
      simpa [assemble,strength,vecMulVec] using h
  · exact strength_eq hx

theorem packet_mode (ε r : ℝ) (b : Bool) {x : Point} (hx : x.1 ∈ MassiveModes.region 0) :
    assemble (fun i => profile ε r b i x) =
      (SpectralBoost.damp (ε/2) x.1 : ℂ) •
        mode (MassiveModes.shell hx (SpinorPackets.angle x))
          (if b then spinor x else star (spinor x)) (MassiveModes.axis r) := by
  rw [mode, ← polarization b hx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [assemble,profile,
    SpacelikeModes.scalar_profile hx ε r (SpinorPackets.angle x)] <;> ring

theorem spacelike (y : Four) (hy : 0 < SpinStatistics.interval y) :
    ∃ A : Spinor, matrix A *ᵥ MassiveModes.axis (Real.sqrt (SpinStatistics.interval y)) = y ∧
    ∀ (x : Point) (hx : x.1 ∈ MassiveModes.region 0) (ε : ℝ),
      mat A * assemble (fun i => profile ε (Real.sqrt (SpinStatistics.interval y)) true i x) *
        (mat A)ᵀ = (SpectralBoost.damp (ε/2) x.1 : ℂ) •
          mode (A • MassiveModes.shell hx (SpinorPackets.angle x)) (mat A *ᵥ spinor x) y := by
  obtain ⟨A,hA⟩ := SpacelikeModes.align y hy
  refine ⟨A,hA,fun x hx ε => ?_⟩
  rw [packet_mode ε _ true hx, Matrix.mul_smul, Matrix.smul_mul,
    ← mode_covariant A, hA, if_pos rfl]

end
end FromAxioms.PhotonPolarization
