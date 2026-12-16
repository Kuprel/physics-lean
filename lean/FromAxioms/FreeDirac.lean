import FromAxioms.SpinorAdjoint
import FromAxioms.Soft

/-!
# The free Dirac Hamiltonian on L² of three-space

With the project's mostly-plus Clifford convention the time equation is
i ∂ₜ ψ = (i m γ⁰ + i γ⁰ γʲ ∂ⱼ) ψ. The coefficients below have precisely
these signs, and the physical momentum is 2π times Fourier frequency.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv
open Matrix Soft
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

abbrev realize := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)

def free (m : ℝ) : Coeff where
  mass := realize ((m : ℂ) • I • g0)
  velocity i := realize (-(g0 * gam i.succ))

def symbol (m : ℝ) (k : X) : Mat :=
  (m : ℂ) • I • g0 + ∑ i, (freq k i : ℂ) • (-(g0 * gam i.succ))

def energy (m : ℝ) (k : X) : ℝ := Real.sqrt (m^2 + ∑ i, (freq k i)^2)

theorem symbol_eq (m : ℝ) (k : X) :
    multiplier (free m) k = realize (symbol m k) := by
  simp only [multiplier,free,symbol,map_add,map_sum,map_smul]

theorem matrix_form (m : ℝ) (k : X) :
    let u : ℂ := freq k 0
    let v : ℂ := freq k 1
    let w : ℂ := freq k 2
    symbol m k =
      !![-w, -u+I*v, m*I, 0;
         -u-I*v, w, 0, m*I;
         -m*I, 0, w, u-I*v;
         0, -m*I, u+I*v, -w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbol,Fin.sum_univ_three,gam,g0,g1,g2,g3] <;> ring

theorem symmetric (m : ℝ) (k : X) : (symbol m k).IsHermitian := by
  rw [matrix_form]
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem hermitian (m : ℝ) : Hermitian (free m) := by
  intro k v w
  rw [symbol_eq]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmetric m k) v w

/-- Essential self-adjointness on the smooth compactly supported domain. -/
theorem free_essential (m : ℝ) :
    (minimal (free m)).IsClosable ∧ IsSelfAdjoint (minimal (free m)).closure ∧
    ∀ x : Space, x ∈ (minimal (free m)).domain ↔
      ∃ f : X → S, ∃ hc : HasCompactSupport f, ∃ hs : ContDiff ℝ ∞ f,
        embed (hc.toSchwartzMap hs) = x :=
  ⟨(self_adjoint (hermitian m)).2.1,(self_adjoint (hermitian m)).2.2.2,
    fun _ => test_domain (hermitian m)⟩


end
end FromAxioms.DiracHamiltonian
