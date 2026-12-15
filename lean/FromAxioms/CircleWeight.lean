import FromAxioms.LightPlane

/-!
# A nonzero rotation eigenvector at a light ray

A continuous diagonal coefficient which is nonzero at the identity
has a nonzero integer Fourier mode. Averaging the orbit in that mode
selects an eigenvector for every rotation.
-/

namespace FromAxioms.CircleWeight
open MeasureTheory SpinLittle ContinuousSpin LightPlane LittleCyclic
open UnitarySchur CompactMoments
noncomputable section

def mode (n : ℤ) : C(Circle,ℂ) :=
  ⟨fun z => (↑(z^n):ℂ),continuous_subtype_val.comp (continuous_id.zpow n)⟩

theorem mode_apply (n : ℤ) (z : Circle) : mode n z = (z:ℂ)^n := Circle.coe_zpow _ _

theorem length (n : ℤ) (z : Circle) : ‖mode n z‖ = 1 := Circle.norm_coe _

theorem mul (n : ℤ) (z w : Circle) : mode n (z*w) = mode n z * mode n w := by
  simp only [mode_apply,Circle.coe_mul,mul_zpow]

theorem neg (n : ℤ) (z : Circle) : mode (-n) z * mode n z = 1 := by
  rw [mode_apply,mode_apply,← zpow_add₀ (Circle.coe_ne_zero z),neg_add_cancel,zpow_zero]

theorem harmonic (f : C(Circle,ℂ)) (h : f 1 ≠ 0) :
    ∃ n, (∫ z, mode n z * f z ∂σ) ≠ 0 := by
  have u (k : ℤ) : raises mode (mode k) := by
    intro j
    refine ⟨k+j,1,?_⟩
    rw [one_smul]
    ext1 z
    simp only [ContinuousMap.mul_apply,mode_apply,zpow_add₀ (Circle.coe_ne_zero z)]
  refine CompactMoments.detect σ mode ⟨0,by ext1; simp [mode_apply]⟩ ?_ f 1 h
  intro x y ne
  have e : star (mode 1) = mode (-1) := by
    ext1 z
    simp [mode_apply,← Circle.coe_inv_eq_conj]
  exact ⟨mode 1,by simpa [mode_apply] using (show (x:ℂ) ≠ (y:ℂ) from
    fun e => ne (Circle.ext e)),u _,by rw [e]; exact u _⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Unitary ↥Light H} (strong : ∀ x, Continuous fun A => V A x)

def Weight (V : Unitary ↥Light H) (n : ℤ) (x : H) :=
  ∀ z : Circle, V (rotation z) x = mode n z • x

def select (V : Unitary ↥Light H) (n : ℤ) (x : H) :=
  ∫ z : Circle, mode n z • V (rotation z) x ∂σ

include strong in
theorem integrable (n : ℤ) (x : H) :
    Integrable (fun z : Circle => mode n z • V (rotation z) x) σ :=
  ((mode n).continuous.smul ((strong x).comp rot_cont)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

variable [CompleteSpace H]

include strong in
theorem eigen (n : ℤ) (x : H) : Weight V (-n) (select V n x) := by
  intro w
  change op V (rotation w) (select V n x) = _
  unfold select
  rw [← (op V (rotation w)).integral_comp_comm (integrable strong n x)]
  conv_rhs => rw [← integral_mul_left_eq_self _ w,← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [map_smul,mul,smul_smul,← mul_assoc,neg,one_mul,rot_mul,map_mul]
  rfl

include strong in
theorem exists_weight [Nontrivial H] :
    ∃ (n : ℤ) (x : H), Weight V n x ∧ x ≠ 0 := by
  obtain ⟨w,nw⟩ := exists_ne (0:H)
  let f : C(Circle,ℂ) := ⟨fun z => inner ℂ w (V (rotation z) w),
    continuous_const.inner ((strong w).comp rot_cont)⟩
  have h : f 1 ≠ 0 := by
    change inner ℂ w (V (rotation 1) w) ≠ 0
    rw [rot_one,map_one]
    exact fun a => nw (inner_self_eq_zero.mp a)
  obtain ⟨n,c⟩ := harmonic f h
  refine ⟨-n,select V n w,eigen strong n w,fun eq => c ?_⟩
  have e := integral_inner (𝕜 := ℂ) (integrable strong n w) w
  change _ = inner ℂ w (select V n w) at e
  simp only [eq,inner_zero_right,inner_smul_right] at e
  exact e

end
end FromAxioms.CircleWeight
