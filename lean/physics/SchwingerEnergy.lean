import physics.SchwingerSpace

/-!
# Spectrum of the reconstructed Hamiltonian

Control the full graph norm away from the real axis. The conjugate
spectral parameter controls the orthogonal complement of the range.
This upgrades the real energy estimate to a statement about the complex
resolvent, including the vacuum eigenvalue.
-/
namespace Theory.SchwingerEnergy
open EuclideanGap (eigenvalue nonreal)
open SmearFourth (Weak)
open SchwingerSpace (space Ω H spec)
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

theorem massive : 0 ∈ spec ht hs ∧
    ∀ z ∈ spec ht hs, z = 0 ∨ ∃ r : ℝ, 1/16 ≤ r ∧ z = (r:ℂ) := by
  refine ⟨@eigenvalue (space ht hs) (space ht hs).normedAddCommGroup
    (space ht hs).innerProductSpace (H ht hs) (Ω ht hs)
    (SchwingerSpace.normalized ht hs) (SchwingerSpace.gap ht hs).1,fun z h => ?_⟩
  have p : z.im = 0 := by
    by_contra q
    exact h (@nonreal (space ht hs) (space ht hs).normedAddCommGroup
      (space ht hs).innerProductSpace (SchwingerSpace.complete ht hs) (H ht hs)
      (HeatGenerator.self_adjoint (SchwingerSpace.flow ht hs)) z q)
  have e : z = (z.re:ℂ) := Complex.ext rfl p
  rw [e] at h
  rcases SchwingerSpace.spectrum ht hs h with u|u
  · exact Or.inl (e.trans (by rw [u,Complex.ofReal_zero]))
  exact Or.inr ⟨z.re,u,e⟩

end
end Theory.SchwingerEnergy
