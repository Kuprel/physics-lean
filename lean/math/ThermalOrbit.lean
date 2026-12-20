import math.ThermalPure

/-!
# An explicit rotating family with occupied modes on both sides

Use 48 copies at L = 16. In a second copy the two lowest
antiperiodic modes are occupied. The remaining 46 copies are empty.
The first copy then has integral chiral energies j and k.
-/
namespace Theory.ThermalCircle.Orbit
noncomputable section
set_option autoImplicit false
open Wave Real AdSCylinder

def rest : System 47 := active (ThermalCircle.empty 46) 0 0
def member (j k : ℕ) : System 48 := active rest j k

theorem shift : offsets rest = (-(1:ℝ)/2,-(1:ℝ)/2) := by
  have h := active_energy (ThermalCircle.empty 46) 0 0
  rw [offsets,rest,h.1,h.2,offsets,(zero_modes _).1,(zero_modes _).2,frequency]
  norm_num

theorem charges (j k : ℕ) :
    plus 48 (member j k) = (j:ℝ) ∧ minus 48 (member j k) = (k:ℝ) := by
  have a := active_energy rest j k
  rw [shift,frequency,frequency] at a
  change plus (47+1) (active rest j k) = _ ∧ minus (47+1) (active rest j k) = _
  rw [a.1,a.2]
  dsimp
  constructor <;> ring

def geometry (j k : ℕ) : Global 16 :=
  eigen (by norm_num : (16:ℝ) ≠ 0) 1 rest (Fin.last j) (Fin.last k)

theorem metric_eq (j k : ℕ) (p : Cylinder) :
    let A := Matrix.diagonal ![(16:ℝ),1,1]
    metricTensor (geometry j k) p =
      A.transpose * BTZ.metric ((16:ℝ)⁻¹ ^ 2) (8 * mass 16 j k) (4 * angular j k)
        (16 * exp p.2.2) * A := by
  have h := eigen_metric (by norm_num : (16:ℝ) ≠ 0) 1 rest (Fin.last j) (Fin.last k) p
  have a := charges j k
  unfold member at a
  simpa only [Fin.val_last,a.1,a.2,mul_one,geometry] using h

theorem family (s : ℕ) :
    BTZQuotient.Radii 16 1 (mass 16 (4*(s:ℝ)^2) (s^2)) (angular (4*(s:ℝ)^2) (s^2))
      (24*s) (8*s) := by
  constructor
  · rw [abs_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  · unfold mass
    ring
  · unfold angular
    ring

theorem escape (s : ℕ) (r : ℝ) :
    let u := member (4*s^2) (s^2)
    let E := plus 48 u
    let F := minus 48 u
    BTZQuotient.Escapes 16 1 (mass 16 E F) (angular E F) r ↔ 24*s < r := by
  simp only [(charges _ _).1,(charges _ _).2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (family s).escape_iff (by norm_num) one_pos

end
end Theory.ThermalCircle.Orbit
