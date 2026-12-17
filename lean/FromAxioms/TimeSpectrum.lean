import FromAxioms.TimeGenerators
import FromAxioms.SchwingerEnergy

/-!
# Spectrum of each timelike generator

The spectral statement concerns the full complex resolvent of the
closed operator on the physical Hilbert space in every Lorentz frame.
-/

namespace FromAxioms.TimeSpectrum
open WightmanDomain TimeGenerators
open TimeRealization (Space)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open EuclideanGap (spectrum)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht) (M : Space A) (D : Motion M PlanePoincare)

theorem positive (a : ℝ) {x y : M.F} (h : (x,y) ∈ (H A M D a).graph) :
    0 ≤ (⟪x,y⟫_ℂ).re := le_trans (by positivity) (energy A M D a h)

theorem massive (a : ℝ) : 0 ∈ spectrum (H A M D a) ∧
    ∀ z ∈ spectrum (H A M D a), z = 0 ∨ ∃ r : ℝ, 1/16 ≤ r ∧ z = (r:ℂ) := by
  refine ⟨SchwingerEnergy.eigenvalue (B := H A M D a)
    (TimeRealization.vacuum_norm A M) (fixed A M D a),fun z h => ?_⟩
  have adj : IsSelfAdjoint (H A M D a) := Stone.self_adjoint _
  have p : z.im = 0 := by
    by_contra q
    exact h (SchwingerEnergy.nonreal adj q)
  have e : z = (z.re:ℂ) := Complex.ext rfl p
  rw [e] at h
  rcases SchwingerSpace.real_spectrum adj (positive A M D a) (gap A M D a) h with u|u
  · exact Or.inl (e.trans (by rw [u,Complex.ofReal_zero]))
  exact Or.inr ⟨z.re,u,e⟩

theorem invariant {x : M.F} (h : ∀ u, D.U (PlanePoincare.translate u) x = x) :
    ∃ z : ℂ, x = z • (Ω M).val := by
  apply unique A M D 0
  rw [graph_iff,smul_zero]
  change HasDerivAt (fun s => D.U (PlanePoincare.translate (PlaneAction.boost.L 0 (s,0))) x) 0 0
  simp only [h]
  exact hasDerivAt_const _ _

end
end FromAxioms.TimeSpectrum
