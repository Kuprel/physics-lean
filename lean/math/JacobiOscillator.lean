import math.JacobiReadout
import math.TimelikePacketScale

/-!
# The anti-de Sitter probe without a time stamp

Evolve the three preparations with the one-dimensional normal Jacobi law.
A nondegenerate record determines the radius even if the elapsed time is
unknown. The full record repeats after a complete rotation.
-/

namespace Theory.EinsteinGeometry.NullPacket.Radius
noncomputable section
open JacobiEvolution JacobiEvolution.Relational Matrix
open scoped Matrix.Norms.Operator Real

private def scalarBlock (r : ℝ) : Screen 1 := Matrix.of fun _ _ => r

private theorem scalar_rate {x : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt x v t) :
    HasDerivAt (fun u => scalarBlock (x u)) (scalarBlock v) t :=
  (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mpr fun _ _ => h

variable {L : ℝ}

private theorem column (L : ℝ) (x v : ℝ → ℝ)
    (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (-(1 / L^2 * x t)) t) (t : ℝ) :
    J (clock L).K 0 (scalarBlock (x 0),scalarBlock (v 0)) t = scalarBlock (x t) := by
  have h : ∀ u, Raychaudhuri.Deviation (fun r => scalarBlock (x r))
      (fun r => scalarBlock (v r)) (clock L).K u := by
    intro u
    refine ⟨scalar_rate (dx u), (scalar_rate (dv u)).congr_deriv ?_⟩
    ext i j
    simp [clock,scalarBlock,Matrix.mul_apply]
  exact (congrArg Prod.fst (JacobiEvolution.unique (clock L).cont 0 t h)).symm

private theorem scalar_one : scalarBlock 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j; rfl

theorem position_A (l : L ≠ 0) (t : ℝ) : A (clock L) 0 t = Real.cos (t/L) := by
  have h := column L (fun u => Real.cos (u/L)) (fun u => -Real.sin (u/L) / L)
    (fun u => (((hasDerivAt_id' u).div_const L).cos).congr_deriv (by ring))
    (fun u => (((((hasDerivAt_id' u).div_const L).sin).neg).div_const L).congr_deriv
      (by field_simp)) t
  simp only [zero_div,Real.cos_zero,Real.sin_zero,neg_zero,scalar_one,
    show scalarBlock 0 = 0 from rfl] at h
  rw [A,h]
  rfl

theorem position_B (l : L ≠ 0) (t : ℝ) : B (clock L) 0 t = L * Real.sin (t/L) := by
  have h := column L (fun u => L * Real.sin (u/L)) (fun u => Real.cos (u/L))
    (fun u => ((((hasDerivAt_id' u).div_const L).sin).const_mul L).congr_deriv
      (by field_simp))
    (fun u => (((hasDerivAt_id' u).div_const L).cos).congr_deriv (by field_simp)) t
  simp only [zero_div,Real.cos_zero,Real.sin_zero,mul_zero,scalar_one,
    show scalarBlock 0 = 0 from rfl] at h
  rw [B,h]
  rfl

def snapshot (L t : ℝ) := sample (clock L) 0 t

theorem snapshot_eq (l : L ≠ 0) (t : ℝ) :
    snapshot L t = encode (Real.cos (t/L)) (L * Real.sin (t/L)) := by
  rw [snapshot,sample_eq,position_A l,position_B l]

theorem baseline (L t : ℝ) : (snapshot L t).base = signal L t := by
  change transition ((clock L).propagator 0 t) (shift 0 0) = _
  rw [show shift 0 0 = 0 from rfl]
  simp only [transition,Weyl.System.zero,signal,overlap]
  rfl

theorem period (l : L ≠ 0) (t : ℝ) : snapshot L (t + 2*π*L) = snapshot L t := by
  rw [snapshot_eq l,snapshot_eq l,add_div,mul_div_cancel_right₀ _ l,Real.cos_add_two_pi,
    Real.sin_add_two_pi]

theorem repeated (l : 0 < L) (t : ℝ) :
    ∃ u, t < u ∧ snapshot L u = snapshot L t :=
  ⟨t + 2*π*L,lt_add_of_pos_right _ (by positivity),period l.ne' t⟩

end
end Theory.EinsteinGeometry.NullPacket.Radius
