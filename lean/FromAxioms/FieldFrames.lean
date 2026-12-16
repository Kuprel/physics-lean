import FromAxioms.SpacelikeModes
import FromAxioms.MassiveSpinorField

/-!
# Regulated fields in transported momentum coordinates

An observer A labels the integration variables by the rest coordinates y
and uses physical momentum Λ(A) p(y). Transport the observer, the spin
basis and the imaginary-time displacement together. In these coordinates
the same finite-particle algebra serves every observer. This is passive
frame covariance, with no assertion of a limit of point operators.
-/
namespace FromAxioms.FieldFrames
noncomputable section
open MeasureTheory Matrix SpinFrame SpinorPackets MassiveModes MassiveSpinors
open scoped ComplexConjugate InnerProductSpace

variable {m ε : ℝ}

/-- The profile at x enters as a bra in an annihilator. -/
def phase (m : ℝ) (A : Spinor) (x : Four) (y : Point) : ℂ :=
  let k := matrix A *ᵥ momentum m (angle y) y.1
  Complex.exp ((↑(k ⬝ᵥ (Gauge.metric *ᵥ (-x))) : ℂ) * Complex.I)

theorem phase_continuous (m : ℝ) (A : Spinor) (x : Four) : Continuous (phase m A x) := by
  have h (i : Fin 4) : Continuous (fun y : Point => momentum m (angle y) y.1 i) := by
    fin_cases i <;> simp [momentum,angle,SpectralBoost.energy] <;> fun_prop
  unfold phase
  simp only [mulVec, dotProduct]
  fun_prop

theorem phase_covariant (m : ℝ) (A B : Spinor) (x : Four) :
    phase m (B*A) (matrix B *ᵥ x) = phase m A x := by
  funext y
  simp only [phase]
  rw [matrix_mul,← mulVec_mulVec,← mulVec_neg,
    ← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,(SpinFrame.frame B).eq]

abbrev One (m : ℝ) := Lp ℂ 2 (μ m)

theorem modulated (A : Spinor) (x : Four) (f : One m) :
    MemLp (fun y => phase m A x y * f y) 2 (μ m) := by
  apply (Lp.memLp f).congr_norm
    ((phase_continuous m A x).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards with y
  simp only [Pi.mul_apply,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul]

def shift (A : Spinor) (x : Four) (f : One m) : One m :=
  (modulated A x f).toLp _

theorem shift_covariant (A B : Spinor) (x : Four) (f : One m) :
    shift (B*A) (matrix B *ᵥ x) f = shift A x f := by
  apply Lp.ext
  refine ((modulated _ _ f).coeFn_toLp.trans ?_).trans (modulated A x f).coeFn_toLp.symm
  simp only [phase_covariant]
  exact Filter.EventuallyEq.rfl

theorem on_axis (r : ℝ) {y : Point} (hy : y.1 ∈ region m) :
    ScalarField.profile ε 0 r y.1 =
      phase m 1 (-axis r) y * ScalarField.profile ε 0 0 y.1 := by
  rw [SpacelikeModes.scalar_profile hy ε r (angle y),
    SpacelikeModes.scalar_profile hy ε 0 (angle y)]
  have e : axis 0 = 0 := by ext i; fin_cases i <;> simp [axis]
  rw [e, SpinWave.phase_zero,mul_one,mul_comm]
  simp only [phase,matrix_one,one_mulVec,neg_neg,SpinWave.phase,shell]

def spin (hm : 0 < m) (he : 0 < ε) (A : Spinor) (x : Four) (b : Bool) (i : Index) : H m :=
  fun s => shift A x (packet hm he 0 b i s)

theorem spin_covariant (hm : 0 < m) (he : 0 < ε) (A B : Spinor) (x : Four) (b : Bool) (j : Index) :
    spin hm he (B*A) (matrix B *ᵥ x) b j = spin hm he A x b j := by
  funext s
  exact shift_covariant A B x _

theorem spin_axis (hm : 0 < m) (he : 0 < ε) (r : ℝ) (b : Bool) (i : Index) :
    spin hm he 1 (-axis r) b i = packet hm he r b i := by
  funext s
  apply Lp.ext
  refine ((modulated _ _ _).coeFn_toLp.trans ?_).trans (square_integrable hm he r b i s).coeFn_toLp.symm
  filter_upwards [supported m,(square_integrable hm he 0 b i s).coeFn_toLp] with y hy e
  simp only [packet,e,profile,on_axis r hy]
  ring


/-- The spin basis at y is transported by A. Its column matrix is
pol(m,A B(y),b), by `MassiveSpinors.transform`. -/
def component (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (A : Spinor) (x : Four) (j : Index) :=
  ChargedExterior.psi (κ • bra (spin hm he A x false j)) (lam • spin hm he A x true j)

def spinor (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (A : Spinor) (x : Four) (i : Index) :=
  ∑ j, rep (mat A) i j • component hm he κ lam A x j

theorem spinor_covariant (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ)
    (A B : Spinor) (x : Four) (i : Index) :
    spinor hm he κ lam (B*A) (matrix B *ᵥ x) i =
      ∑ j, rep (mat B) i j • spinor hm he κ lam A x j := by
  have e (j : Index) :
      component hm he κ lam (B*A) (matrix B *ᵥ x) j = component hm he κ lam A x j := by
    rw [component,component,spin_covariant,spin_covariant]
  simp only [spinor,e, mat_mul,rep_mul,Matrix.mul_apply,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]

theorem spinor_axis (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (r : ℝ) (i : Index) :
    spinor hm he κ lam 1 (-axis r) i = MassiveSpinorField.field hm he κ lam r i := by
  have e : rep (mat 1) = 1 := by simp [rep,mat_one,dual,fromBlocks_one]
  simp [spinor,e,Matrix.one_apply,component,spin_axis,MassiveSpinorField.field]

theorem finite (m : ℝ) (he : 0 < ε) :
    MemLp (fun y : Point => ScalarField.profile ε 0 0 y.1) 2 (μ m) := by
  have hc : Continuous (fun y : Point => ScalarField.profile ε 0 0 y.1) := by
    unfold ScalarField.profile VacuumModes.wave
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp only [square]
  exact (MassiveModes.finite m he).comp_fst angleMeasure

def scalarPacket (m : ℝ) (he : 0 < ε) (A : Spinor) (x : Four) : One m :=
  shift A x ((finite m he).toLp _)

def scalar (m : ℝ) (he : 0 < ε) (κ lam : ℂ) (A : Spinor) (x : Four) :=
  let f := scalarPacket m he A x
  FieldPolynomials.field (κ • ((innerₛₗ ℂ f).comp (LinearMap.fst ℂ (One m) (One m)))) (0,lam • f)

def scalarStar (m : ℝ) (he : 0 < ε) (κ lam : ℂ) (A : Spinor) (x : Four) :=
  let f := scalarPacket m he A x
  FieldPolynomials.field (conj lam • ((innerₛₗ ℂ f).comp (LinearMap.snd ℂ (One m) (One m))))
    (conj κ • f,0)

theorem scalar_covariant (m : ℝ) (he : 0 < ε) (κ lam : ℂ) (A B : Spinor) (x : Four) :
    scalar m he κ lam (B*A) (matrix B *ᵥ x) = scalar m he κ lam A x ∧
    scalarStar m he κ lam (B*A) (matrix B *ᵥ x) = scalarStar m he κ lam A x := by
  simp only [scalar,scalarStar,scalarPacket,shift_covariant,and_self]


def starComponent (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (A : Spinor) (x : Four) (j : Index) :=
  ChargedExterior.adjoint (conj lam • bra (spin hm he A x true j)) (conj κ • spin hm he A x false j)

def spinorStar (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (A : Spinor) (x : Four) (i : Index) :=
  ∑ j, conj (rep (mat A) i j) • starComponent hm he κ lam A x j

theorem spinorStar_covariant (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ)
    (A B : Spinor) (x : Four) (i : Index) :
    spinorStar hm he κ lam (B*A) (matrix B *ᵥ x) i =
      ∑ j, conj (rep (mat B) i j) • spinorStar hm he κ lam A x j := by
  have e (j : Index) :
      starComponent hm he κ lam (B*A) (matrix B *ᵥ x) j = starComponent hm he κ lam A x j := by
    rw [starComponent,starComponent,spin_covariant,spin_covariant]
  simp only [spinorStar,e, mat_mul,rep_mul,Matrix.mul_apply,map_sum,map_mul,
    Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]

theorem spinorStar_axis (hm : 0 < m) (he : 0 < ε) (κ lam : ℂ) (r : ℝ) (i : Index) :
    spinorStar hm he κ lam 1 (-axis r) i = MassiveSpinorField.fieldStar hm he κ lam r i := by
  have e : rep (mat 1) = 1 := by simp [rep,mat_one,dual,fromBlocks_one]
  simp [spinorStar,e,Matrix.one_apply,starComponent,spin_axis,MassiveSpinorField.fieldStar]

theorem scalar_axis (m : ℝ) (he : 0 < ε) (r : ℝ) :
    ∀ᵐ y ∂μ m, scalarPacket m he 1 (-axis r) y = ScalarField.profile ε 0 r y.1 := by
  filter_upwards [supported m, (modulated 1 (-axis r) ((finite m he).toLp _)).coeFn_toLp,
    (finite m he).coeFn_toLp] with y hy e h
  rw [scalarPacket,shift,e,h,on_axis r hy]

theorem inner_axis (m : ℝ) (he : 0 < ε) (l r : ℝ) :
    ⟪scalarPacket m he 1 (-axis l),scalarPacket m he 1 (-axis r)⟫_ℂ =
      ⟪MassiveScalar.packet m he l,MassiveScalar.packet m he r⟫_ℂ := by
  rw [MassiveScalar.packet_inner,L2.inner_def,LocalSpin.W,← azimuth]
  apply integral_congr_ae
  filter_upwards [scalar_axis m he l,scalar_axis m he r] with y h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply',ScalarField.overlap,VacuumModes.wave,← Complex.exp_add]
  congr 1
  unfold SpectralBoost.energy
  push_cast
  linear_combination ((ε:ℂ)*y.1.1 + ε*y.1.2) * Complex.I_sq

theorem scalar_value (m : ℝ) (he : 0 < ε) (κ lam : ℂ) (ζ l r : ℝ) :
    (FieldPolynomials.vacuum (scalar m he κ lam 1 (-axis l)
      (scalarStar m he κ lam 1 (-axis r) 1)) +
    ζ * FieldPolynomials.vacuum (scalarStar m he κ lam 1 (-axis r)
      (scalar m he κ lam 1 (-axis l) 1))) / MassiveScalar.normFactor =
    ScalarField.value κ lam ζ (MassiveScalar.packet m he l) (MassiveScalar.packet m he r) := by
  simp only [scalar,scalarStar,FieldPolynomials.two_point,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply,innerₛₗ_apply_apply,
    inner_smul_right,inner_axis,ScalarField.value,ScalarField.phi,ScalarField.phiStar,
    ScalarField.particle,ScalarField.anti,MassiveScalar.normFactor]

end
end FromAxioms.FieldFrames
