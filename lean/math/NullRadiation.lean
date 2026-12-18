import math.EinsteinWaveVacuum
import math.Maxwell

/-!
# Electromagnetic radiation in an exact wave metric

The field has the form du ∧ (X dx + Y dy). Raising both indices and
contracting its stress are independent of the profile H of the metric.
Einstein's tensor and the Maxwell stress both have only a uu component.
No linearization in either amplitude is used.
-/

namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Matrix Curvature FirstOrderAction

variable {A : Type*} [CommRing A]

def radiation (X Y : A) : Mat 4 A :=
  !![0,0,X,Y; 0,0,0,0; -X,0,0,0; -Y,0,0,0]

def beam (ρ : A) : Mat 4 A :=
  !![ρ,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,0]

theorem antisymmetric (X Y : A) : (radiation X Y)ᵀ = -radiation X Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [radiation]

theorem raised (H X Y : A) :
    inverse H * radiation X Y * inverse H =
    !![0,0,0,0; 0,0,X,Y; 0,-X,0,0; 0,-Y,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radiation,inverse,Matrix.mul_apply,Fin.sum_univ_four]

theorem contraction (H X Y : A) :
    radiation X Y * inverse H * (radiation X Y)ᵀ = beam (X^2 + Y^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radiation,inverse,beam,Matrix.mul_apply,Fin.sum_univ_four,sq]

theorem null_invariant (H X Y : A) : Maxwell.invariant (inverse H) (radiation X Y) = 0 := by
  have eq : (radiation X Y)ᵀ * inverse H * radiation X Y = beam (X^2 + Y^2) := by
    rw [← contraction H X Y, antisymmetric, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg]
  rw [Maxwell.invariant, eq]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp [beam, inverse]

variable [Algebra ℝ A]

theorem radiation_stress (H X Y : A) :
    Maxwell.stress (metric H) (inverse H) (radiation X Y) = beam (X^2 + Y^2) := by
  rw [Maxwell.stress, null_invariant, smul_zero, zero_smul, sub_zero, contraction]

variable (W : Wave A)

theorem trace_symbols (i : Fin 4) : Matrix.trace (W.symbols i) = 0 := by
  simp [symbols, block, trace, diag_apply, Fin.sum_univ_four]

/-- For fields invariant along the parallel null coordinate, the source
is exactly minus the transverse divergence. -/
theorem radiation_current (X Y : A) (hx : W.δ 1 X = 0) (hy : W.δ 1 Y = 0) :
    Maxwell.current W.δ W.patch.connection (inverse W.H) (radiation X Y) =
      ![-(W.δ 2 X + W.δ 3 Y),0,0,0] := by
  rw [W.connection]
  let J := Maxwell.current W.δ W.symbols (inverse W.H) (radiation X Y)
  have up (i : Fin 4) : (inverse W.H *ᵥ J) i =
      ![0,-(W.δ 2 X + W.δ 3 Y),0,0] i := by
    change (∑ j, inverse W.H i j * Maxwell.current _ _ _ _ j) = _
    rw [Maxwell.raise_current W.δ W.symbols (metric W.H) (inverse W.H)
      W.torsion (symmetric _) (cancel _) W.compatible _ (antisymmetric _ _)]
    simp only [W.trace_symbols, zero_mul, Finset.sum_const_zero, add_zero, raised]
    fin_cases i <;> simp [Fin.sum_univ_four, hx, hy]
    ring
  change J = _
  have eq := funext up
  rw [← Matrix.one_mulVec J, ← cancel W.H, ← mulVec_mulVec, eq]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, metric, Fin.sum_univ_four]

/-- For a null stress, the trace forces the cosmological parameter to
vanish. The transverse Poisson equation suffices for all sixteen entries. -/
theorem beam_equation [Nontrivial A] (ρ : A) (Λ κ : ℝ) :
    W.patch.Equation Λ κ (beam ρ) ↔ Λ = 0 ∧ -W.laplacian = κ • ρ := by
  unfold Patch.Equation
  rw [W.einstein, W.ricci_matrix]
  change (_ : Mat 4 A) + Λ • metric W.H = κ • beam ρ ↔ _
  constructor
  · intro eq
    have h := congrArg (fun T => T 2 2) eq
    simp only [Matrix.add_apply, Matrix.smul_apply] at h
    have z : algebraMap ℝ A Λ = 0 := by
      simpa [metric,beam,Algebra.smul_def] using h
    have l := (algebraMap ℝ A).injective (z.trans (map_zero _).symm)
    refine ⟨l, ?_⟩
    simpa [l,beam] using congrArg (fun T => T 0 0) eq
  · rintro ⟨rfl,eq⟩
    rw [zero_smul, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [beam, eq]

theorem einstein_maxwell [Nontrivial A] (X Y : A) (Λ κ : ℝ) :
    W.patch.Equation Λ κ (Maxwell.stress (metric W.H) (inverse W.H) (radiation X Y)) ↔
      Λ = 0 ∧ -W.laplacian = κ • (X^2 + Y^2) := by
  rw [radiation_stress, W.beam_equation]

end
end Theory.EinsteinGeometry.Wave
