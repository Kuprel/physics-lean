import math.PhotonLaunch

/-!
# A phase-independent photon kernel

On null momenta the two-test product can be written in terms of two
copies of the momentum matrix. This removes the need to choose a spinor
phase consistently between two different Lorentz frames.
-/
namespace Theory.MaxwellReadings
noncomputable section
open MeasureTheory SpinFrame SpinPoincare MaxwellModes Matrix PhotonField
open scoped ComplexConjugate

def packed (b : Bool) (q : Four) : Mat :=
  if b then pack q else (pack q).map (starRingEnd ℂ)

def kernel (f k : Test) (b : Bool) (q : Four) : ℂ :=
  ∑ u, ∑ v, ∑ i, ∑ j, conj (testMatrix f b q i j) * testMatrix k b q u v *
    packed b q u i * packed b q v j

def atSpinor (f : Test) (b : Bool) (q : Four) (z : Column) : ℂ :=
  trace (testMatrix f b q * strength z)

theorem kernel_factor (f k : Test) (b : Bool) (q : Four) {z : Column}
    (h : packed b q = momentum z) :
    kernel f k b q = conj (atSpinor f b q z) * atSpinor k b q z := by
  simp only [kernel,atSpinor,trace,diag_apply,Matrix.mul_apply,h,momentum,
    strength,vecMulVec_apply,Pi.star_apply,Complex.star_def,map_sum,map_mul,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem chart_region {p : Point} (hp : p ∈ chart) : p.1 ∈ MassiveModes.region 0 := by
  have hu : 0 < p.1.1 := hp.1.1
  have hv : 0 < p.1.2 := hp.1.2
  exact ⟨hu,hv,by rw [zero_pow (by decide)];positivity⟩

private theorem conjugate_momentum (z : Column) :
    (momentum z).map (starRingEnd ℂ) = momentum (star z) := by
  ext i j
  simp only [momentum,Matrix.map_apply,vecMulVec_apply,Pi.star_apply,map_mul,Complex.star_def]

private theorem conjugate_spin (D : Mat) (z : Column) :
    star (D *ᵥ z) = D.map (starRingEnd ℂ) *ᵥ star z := by
  funext i
  simp only [Pi.star_apply,Complex.star_def,mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]

theorem packed_cone (b : Bool) {p : Point} (hp : p ∈ chart) :
    packed b (cone p) = momentum (sheet b p) := by
  have e : pack (cone p) = momentum (PhotonPolarization.spinor p) :=
    PhotonPolarization.shell (chart_region hp)
  cases b
  · simp [packed,sheet,e,conjugate_momentum]
  · exact e

theorem packed_frame (g : Lifted) (b : Bool) {p : Point} (hp : p ∈ chart) :
    packed b (frameMap g (cone p)) = momentum (spin g b *ᵥ sheet b p) := by
  have e : pack (frameMap g (cone p)) =
      momentum (mat g.linear *ᵥ PhotonPolarization.spinor p) :=
    MaxwellModes.transport g.linear (PhotonPolarization.shell (chart_region hp))
  cases b
  · simp only [packed,sheet,spin,Bool.false_eq_true,ite_false,e,conjugate_momentum,conjugate_spin]
  · exact e

theorem kernel_cone (f k : Test) (b : Bool) {p : Point} (hp : p ∈ chart) :
    kernel f k b (cone p) = conj (amplitude f b 1 p) * amplitude k b 1 p := by
  rw [kernel_factor f k _ _ (packed_cone b hp)]
  simp only [amplitude,atSpinor,shell_matrix]

private theorem trace_cancel (J D F S : Mat) (h : J*D = 1) :
    trace (Jᵀ * F * J * (D * S * Dᵀ)) = trace (F * S) := by
  rw [← Matrix.mul_assoc _ (D * S),← Matrix.mul_assoc _ D, Matrix.mul_assoc _ J D,h,mul_one,trace_mul_comm _ Dᵀ,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,h,transpose_one,one_mul]

theorem atSpinor_frame (g : Lifted) (f : Test) (b : Bool) (q : Four) (z : Column) :
    atSpinor (testAction g f) b (frameMap g q) (spin g b *ᵥ z) =
      character (frameMap g q) g.shift * atSpinor f b q z := by
  have e : strength (spin g b *ᵥ z) = spin g b * strength z * (spin g b)ᵀ := by
    rw [strength,strength,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  have h : spin g⁻¹ b * spin g b = 1 := by rw [← spin_mul,inv_mul_cancel,spin_one]
  rw [atSpinor,atSpinor,transform_matrix,e,smul_mul_assoc,trace_smul,
    trace_cancel _ _ _ _ h,smul_eq_mul]

theorem character_cancel (q x : Four) : conj (character q x) * character q x = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,character,
    Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]

theorem kernel_frame (g : Lifted) (f k : Test) (b : Bool) {p : Point} (hp : p ∈ chart) :
    kernel (testAction g f) (testAction g k) b (frameMap g (cone p)) =
      kernel f k b (cone p) := by
  rw [kernel_factor _ _ _ _ (packed_frame g b hp),kernel_factor _ _ _ _ (packed_cone b hp),
    atSpinor_frame,atSpinor_frame,map_mul,mul_mul_mul_comm,character_cancel,one_mul]

end
end Theory.MaxwellReadings
