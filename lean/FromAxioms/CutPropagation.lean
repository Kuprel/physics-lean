import FromAxioms.TransportEntropy
import FromAxioms.CocycleStrip

/-!
# Propagating entropy finiteness between cuts

Move the weak boost derivative using affine covariance. With one
relative entropy known at the destination, the Fourier moment argument
supplies the other. Only the left orbit needs a strip continuation.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy MeasureTheory Real
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Motion H} {x : H} {t e k : ℝ}

theorem transport_boost (d : Energy (A.about t) x k) (z : Energy A.Z x e) (u : ℝ) :
    ∃ q, Energy (A.about u) x q := by
  let f := fun s => (scale s - 1)*(u-t)
  have df : HasDerivAt f (2*π*(u-t)) 0 := by
    simpa [f,scale] using! ((((hasDerivAt_id' (0:ℝ)).const_mul (2*π)).exp).sub_const 1).mul_const (u-t)
  have zero : f 0 = 0 := by simp [f,scale]
  have m : A.about t 0 x = x := by simp [Motion.factor,scale,A.origin,A.unit]
  refine ⟨_,d.product (z.time zero df) m (by rw [zero,A.origin]) (fun s => ?_)⟩
  rw [Motion.factor,Motion.factor,A.group]
  unfold f
  rw [mul_sub,add_sub_cancel]

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {a : H}

theorem Factors.reverse (p : Factors A M a x 0)
    (inv : ∀ s y, p.V s (A.about 0 s (p.V (-s) y)) = A.about 0 s y) (s : ℝ) :
    p.U s x = A.M s (p.V (-s) x) := by
  apply (p.V s).injective
  rw [← (p.localU s).commutes (p.localV s) x,← p.product,← A.at_zero (p.V (-s) x) s,
    inv]

theorem Factors.energies (p : Factors A M a x 0)
    (inv : ∀ s y, p.V s (A.about 0 s (p.V (-s) y)) = A.about 0 s y)
    (l : Orbit A.Z (fun s => p.V s x)) :
    (∃ e, Energy A.Z x e) ∧
    ∀ s, (∃ f, Energy A.Z (p.U s x) f) ∧ ∃ g, Energy A.Z (p.V s x) g := by
  have e := l.energy 0
  rw [p.startV] at e
  refine ⟨⟨_,e⟩,fun s => ⟨?_,⟨_,l.energy s⟩⟩⟩
  rw [p.reverse inv]
  exact ⟨_,A.scale_energy (l.energy (-s)) s⟩

/-- A single cut with two finite entropies supplies the boost
derivative at every cut for this vector. -/
theorem Factors.at_cut (p : Factors A M a x t) (r : FiniteAt M a x)
    (l : FiniteAt M.commutant a x) (z : Energy A.Z x e) (u : ℝ) :
    ∃ q, Energy (A.about u) x q := by
  obtain ⟨_,d⟩ := p.vacuum r l
  exact transport_boost d z u

theorem actsIn.agree {U : UnitaryOp H} (u : actsIn U M) (x : H) :
    Same M.commutant (U x) x := by
  have h : actsIn U M.commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact u
  exact h.same x

theorem Factors.moved (p : Factors A M a x 0) (s : ℝ) :
    Same M.commutant (A.M s x) (p.U s x) ∧ Same M (A.M s x) (p.V s x) := by
  rw [← A.at_zero x s,p.product]
  refine ⟨?_,(p.localU s).same _⟩
  rw [(p.localU s).commutes (p.localV s) x]
  exact (p.localV s).agree _

end
end FromAxioms.RelativeGraph
