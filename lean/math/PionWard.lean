import Mathlib
import math.Irreducible

/-!
# Two-flavour non-singlet axial Ward identity

Use the real isovector T = τ₁/2. The pseudoscalar correlator is linear
in the flavour matrix at the divergence insertion. The other end has T.
Euclidean q denotes momentum squared.
-/
namespace Theory.Pion
noncomputable section
open Matrix Filter Set Topology

abbrev Masses := ℝ × ℝ
abbrev Flavour := Matrix (Fin 2) (Fin 2) ℝ
def T : Flavour := !![0,1/2;1/2,0]
def diag2 (u d : ℝ) : Flavour := !![u,0;0,d]
def total (p : Masses) := p.1 + p.2

theorem divergence (p : Masses) :
    diag2 p.1 p.2 * T + T * diag2 p.1 p.2 = total p • T := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2,T,total] <;> ring

theorem contact (u d : ℝ) :
    trace (diag2 u d * (T*T + T*T)) = (u+d)/2 := by
  simp [diag2,T,trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- The regular part of the pseudoscalar susceptibility at zero momentum
is left unrestricted here. A stands for the longitudinal axial form
factor. P is the pseudoscalar two-point function. -/
structure Data where
  up : ℝ
  down : ℝ
  massSq : ℝ
  decay : ℝ
  overlap : ℝ
  A : ℝ → ℝ
  P : ℝ → Flavour →ₗ[ℝ] ℝ

namespace Data
variable (D : Data)

def rest := D.P 0 T - D.overlap^2/D.massSq

/-- The non-singlet Ward identity including its equal-time contact term,
and a common isolated pion in the two correlators. The pole can be
approached from the Euclidean side. -/
structure Ward (p : Masses) : Prop where
  positive : 0 < D.massSq
  couples : D.overlap ≠ 0
  identity : ∀ q > -D.massSq, q * D.A q +
    D.P q (diag2 p.1 p.2 * T + T * diag2 p.1 p.2) =
    -trace (diag2 D.up D.down * (T*T + T*T))
  axial : Tendsto (fun q => (q+D.massSq)*D.A q) (𝓝[>] (-D.massSq))
    (𝓝 (D.decay*D.overlap))
  pseudo : Tendsto (fun q => (q+D.massSq)*D.P q T) (𝓝[>] (-D.massSq))
    (𝓝 (D.overlap^2))

variable {D} {p : Masses}

theorem scalar_ward (h : D.Ward p) {q : ℝ} (hq : -D.massSq < q) :
    q*D.A q + total p*D.P q T = -((D.up + D.down)/2) := by
  simpa only [divergence,map_smul,smul_eq_mul,contact] using h.identity q hq

/-- Matching the residues, before evaluating the identity at q = 0. -/
theorem pcac (h : D.Ward p) : D.decay * D.massSq = total p * D.overlap := by
  have q : Tendsto (fun q : ℝ => q) (𝓝[>] (-D.massSq)) (𝓝 (-D.massSq)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have a := (q.mul h.axial).add (h.pseudo.const_mul (total p))
  have b := (q.add_const D.massSq).mul_const (-((D.up + D.down)/2))
  rw [neg_add_cancel,zero_mul] at b
  have e := tendsto_nhds_unique_of_eventuallyEq a b (by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [← scalar_ward h (show -D.massSq < q from hq)]
    ring)
  apply mul_right_cancel₀ h.couples
  linear_combination -e

theorem exact_identity (h : D.Ward p) :
    D.decay^2 * D.massSq = total p * (-((D.up+D.down)/2) - total p * D.rest) := by
  have a := scalar_ward h (neg_lt_zero.mpr h.positive)
  rw [zero_mul,zero_add] at a
  rw [rest,← a]
  have hp := h.positive
  field_simp
  linear_combination (D.decay*D.massSq + total p*D.overlap) * pcac h

end Data
end
end Theory.Pion
