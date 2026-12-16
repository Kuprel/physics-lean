import FromAxioms.GraphCore

/-!
# First-order constant-coefficient Hamiltonians for four-spinors

Spatial Fourier frequency k corresponds to physical momentum 2π k.
The differential expression acts on Schwartz packets and the initial
operator tests only the compactly supported ones.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev S := EuclideanSpace ℂ (Fin 4)
abbrev Op := S →L[ℂ] S
abbrev Packet := 𝓢(X,S)
abbrev Space := Lp S 2 (volume : Measure X)
def basis (i : Fin 3) : X := EuclideanSpace.single i 1

structure Coeff where
  mass : Op
  velocity : Fin 3 → Op

def h (A : Coeff) (φ : Packet) : Packet :=
  postcompCLM A.mass φ + ∑ i : Fin 3,
    (-I) • postcompCLM (A.velocity i) (∂_{basis i} φ)

def freq (k : X) (i : Fin 3) : ℝ := 2 * Real.pi * ⟪k,basis i⟫_ℝ

def multiplier (A : Coeff) (k : X) : Op :=
  A.mass + ∑ i, (freq k i : ℂ) • A.velocity i

theorem mult_cont (A : Coeff) : Continuous (multiplier A) := by
  unfold multiplier freq
  fun_prop

theorem expression (A : Coeff) (φ : Packet) (x : X) :
    h A φ x = A.mass (φ x) + ∑ i, (-I) • A.velocity i (fderiv ℝ φ x (basis i)) := by
  simp only [h,_root_.add_apply,_root_.sum_apply,_root_.smul_apply,
    postcompCLM_apply,lineDerivOp_apply_eq_fderiv]

theorem post_fourier (L : Op) (φ : Packet) (k : X) :
    𝓕 (postcompCLM L φ) k = L (𝓕 φ k) := by
  rw [fourier_coe,fourier_coe,Real.fourier_eq,Real.fourier_eq,
    ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff k).mpr φ.integrable)]
  apply integral_congr_ae
  filter_upwards with x
  simp [postcompCLM_apply,Circle.smul_def]

theorem transform (A : Coeff) (φ : Packet) (k : X) :
    𝓕 (h A φ) k = multiplier A k (𝓕 φ k) := by
  rw [h,FourierTransform.fourier_add,FourierTransform.fourier_sum]
  simp only [FourierTransform.fourier_smul,_root_.add_apply,
    _root_.sum_apply,_root_.smul_apply,post_fourier,multiplier]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh : (inner ℝ · (basis i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (basis i)).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq,_root_.smul_apply,smulLeftCLM_apply_apply hh,
    ← Complex.coe_smul,map_smul,map_smul,smul_smul,smul_smul]
  congr 1
  simp [freq]
  ring_nf
  simp


end
end FromAxioms.DiracHamiltonian
