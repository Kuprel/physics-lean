import math.EventFeedbackSpin

/-!
# From the clocks' Born probabilities to the source in one cell

The cell has physical volume a cubed. One mode has a rest gap and
one has a massless gap with fixed comoving momentum magnitude.
These are effective isotropic modes. The stress used here is
the homogeneous mean, and the vacuum energies are set to zero.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

structure Fluid where
  A : ℝ
  B : ℝ
  dust : 0 < A
  radiation : 0 < B

namespace Fluid

variable (F : Fluid) {a : ℝ}

def energy (a : ℝ) := F.A + F.B/a
def density (a : ℝ) := F.A/a^3 + F.B/a^4
def pressure (a : ℝ) := F.B/(3*a^4)
def volume (a : ℝ) := a^3

theorem cell (p : 0 < a) : F.density a * volume a = F.energy a := by
  unfold density volume energy
  field_simp

theorem work (p : 0 < a) :
    HasDerivAt F.energy (-(F.pressure a) * deriv volume a) a := by
  have d : HasDerivAt volume (3*a^2) a := by
    simpa using! (hasDerivAt_id' a).pow 3
  rw [d.deriv]
  apply (((hasDerivAt_const a F.B).div (hasDerivAt_id' a) p.ne').const_add F.A).congr_deriv
  unfold pressure
  field_simp
  ring

theorem unique_pressure (p : 0 < a) {r : ℝ} :
    deriv F.energy a = -r * deriv volume a ↔ r = F.pressure a := by
  have d : HasDerivAt volume (3*a^2) a := by
    simpa using! (hasDerivAt_id' a).pow 3
  rw [(F.work p).deriv,d.deriv,mul_left_inj' (by positivity : 3*a^2 ≠ 0),neg_inj]
  exact eq_comm

theorem conditions (p : 0 < a) :
    0 < F.pressure a ∧ 3*F.pressure a < F.density a := by
  have s := F.radiation
  have r := F.dust
  rw [pressure,density,show 3*(F.B/(3*a^4)) = F.B/a^4 by ring]
  exact ⟨by positivity,lt_add_of_pos_left _ (by positivity)⟩

theorem trace (p : 0 < a) : F.density a - 3*F.pressure a = F.A/a^3 := by
  unfold density pressure
  field_simp
  ring

theorem conservation {f : ℝ → ℝ} {t H N : ℝ} (p : 0 < f t)
    (w : HasDerivAt f (N*f t*H) t) :
    HasDerivAt (fun s => F.density (f s))
      (-3*N*H*(F.density (f t)+F.pressure (f t))) t := by
  apply (((hasDerivAt_const t F.A).div (w.pow 3) (pow_ne_zero _ p.ne')).add
    ((hasDerivAt_const t F.B).div (w.pow 4) (pow_ne_zero _ p.ne'))).congr_deriv
  simp only [Pi.pow_apply,Nat.cast_ofNat,show 3-1=2 from rfl,show 4-1=3 from rfl]
  unfold density pressure
  field_simp
  ring

end Fluid

structure Pair where
  matter : Spin
  light : Spin
  m : ℝ
  ν : ℝ
  mass : 0 < m
  mode : 0 < ν
  mixing : matter.chance ∈ Ioo (0:ℝ) 1
  visible : light.chance ∈ Ioo (0:ℝ) 1

namespace Pair
variable (P : Pair)

def source : Fluid where
  A := P.m*P.matter.chance
  B := P.ν*P.light.chance
  dust := mul_pos P.mass P.mixing.1
  radiation := mul_pos P.mode P.visible.1

/-- A positive light frequency solves the null dispersion relation
with conserved comoving momentum of magnitude ν. -/
theorem null_gap {a E : ℝ} (p : 0 < a) (v : 0 ≤ E) :
    -(E^2)+P.ν^2/a^2 = 0 ↔ E = P.ν/a := by
  rw [← div_pow,neg_add_eq_zero]
  exact sq_eq_sq₀ v (div_nonneg P.mode.le p.le)

theorem energy (a θ φ : ℝ) :
    (P.matter.turn θ).energy P.m + (P.light.turn φ).energy (P.ν/a) =
      P.source.energy a := by
  rw [Spin.mean,Spin.mean,Spin.same,Spin.same]
  simp only [Fluid.energy,source]
  ring

theorem density {a : ℝ} (p : 0 < a) (θ φ : ℝ) :
    ((P.matter.turn θ).energy P.m + (P.light.turn φ).energy (P.ν/a))/Fluid.volume a =
      P.source.density a := by
  rw [P.energy,← P.source.cell p,mul_div_cancel_right₀ _ (by unfold Fluid.volume; positivity)]

theorem decodes (a : ℝ) :
    P.source.density a = P.m*P.matter.chance/a^3 + P.ν*P.light.chance/a^4 ∧
    P.source.pressure a = P.ν*P.light.chance/(3*a^4) := ⟨rfl,rfl⟩

theorem at_launch :
    P.source.density 1 = P.m*P.matter.chance + P.ν*P.light.chance ∧
    P.source.pressure 1 = P.ν*P.light.chance/3 := by
  simp [Fluid.density,Fluid.pressure,source]

def make {m ν p q : ℝ} (r : 0 < m) (s : 0 < ν) (u : p ∈ Ioo (0:ℝ) 1)
    (v : q ∈ Ioo (0:ℝ) 1) : Pair where
  matter := Spin.prepare p (Ioo_subset_Icc_self u)
  light := Spin.prepare q (Ioo_subset_Icc_self v)
  m := m
  ν := ν
  mass := r
  mode := s
  mixing := by rw [Spin.realizes]; exact u
  visible := by rw [Spin.realizes]; exact v

end Pair

end
end Theory.EventGeometry.Feedback
