import math.MatrixProbe
import math.TraceHusimi

/-!
# Returning the local probe to the traceless singlet sector

The full trace algebra is closed under the matrix Laplacian. At the
output of each polynomial probe, remove the scalar coordinate. Its
matrix elements between traceless external states are unchanged.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open CompletedFock MvPolynomial
open scoped InnerProductSpace

variable {n : ℕ} {f : Poly (Entry n)}

theorem lap_trace_mem (hf : f ∈ traces n) : lap Prod.swap f ∈ traces n := by
  have c := class_of_mem hf
  have h : Alternating (radial f) := factor_iff.mpr ⟨_,c.symmetric,rfl⟩
  have a : Alternating (radial (lap Prod.swap f)) := by
    intro σ
    rw [radial_lap c.invariant, ← lap_rename, h, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  obtain ⟨g,⟨hg,e⟩,_⟩ := class_iff_alternating.mp a
  have eq := restrict_injective hg.invariant c.invariant.laplacian
    (mul_right_cancel₀ (sea_ne n) e)
  exact eq ▸ class_iff_mem.mp hg

theorem jet_mem (hf : f ∈ traces n) (a b : ℕ) : matrixJet n a b f ∈ traces n := by
  induction b generalizing f a with
  | zero =>
    rw [matrixJet]
    exact (traces n).mul_mem (class_iff_mem.mp (class_trace n a)) hf
  | succ b ih =>
    rw [matrixJet]
    exact (traces n).toSubmodule.smul_mem _ ((traces n).sub_mem
      ((traces n).sub_mem (lap_trace_mem (ih hf _)) (ih (lap_trace_mem hf) _))
      ((traces n).toSubmodule.smul_mem _ (ih hf _)))

theorem shifted_mem (hf : f ∈ traces n) (z : ℂ) (m a b : ℕ) :
    shiftedJet n z m a b f ∈ traces n := by
  induction m generalizing a with
  | zero => rw [shiftedJet]; exact jet_mem hf _ _
  | succ m ih =>
    rw [shiftedJet]
    exact (traces n).sub_mem ((traces n).toSubmodule.smul_mem _ (ih _)) (ih _)

theorem probe_mem (hf : f ∈ traces n) (z : ℂ) (d e : ℕ) :
    matrixProbe z d e f ∈ traces n := by
  apply Subalgebra.sum_mem
  intro a _
  apply (traces n).toSubmodule.smul_mem
  exact Subalgebra.sum_mem _ fun b _ => (traces n).toSubmodule.smul_mem _ (shifted_mem hf _ _ _ _)

variable [NeZero n]

def compressed (z : ℂ) (d e : ℕ) (g : singlets n) : singlets n :=
  ⟨center n (matrixProbe z d e g.val),
    center_mem (class_of_mem (probe_mem (class_iff_mem.mp g.property.1) _ _ _))⟩

theorem compressed_pair (z : ℂ) (d e : ℕ) (p q : singlets n) :
    ⟪matrixVector n p,matrixVector n (compressed z d e q)⟫_ℂ =
    ⟪embed p.val,embed (matrixProbe z d e q.val)⟫_ℂ := by
  simpa only [mul_one] using! (center_overlap p.property 1 (matrixProbe z d e q.val)).symm

end
end Theory.MatrixOscillator
