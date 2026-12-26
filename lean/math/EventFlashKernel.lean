import math.EventOpticalTurn

/-!
# Light paths from a common emission

Normalize the conserved energy to one. The impact parameter is
then the angular momentum. Its sign is fixed by choosing the
angular coordinate to increase in the direction of the ray.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set

def limit (G : Exterior) := (√(G.A G.p))⁻¹
def Valid (G : Exterior) (u : ℝ) := u ∈ Ico 0 (limit G)

def turnRate (G : Exterior) (u r : ℝ) := u/r^2/speed G 1 u r
def delayRate (G : Exterior) (u r : ℝ) := 1/G.F (r^2)/speed G 1 u r

def angle (G : Exterior) (s o u : ℝ) := ∫ r in s..o, turnRate G u r
def travel (G : Exterior) (s o u : ℝ) := ∫ r in s..o, delayRate G u r

variable {G : Exterior} {r a u v : ℝ}

theorem limit_pos (G : Exterior) : 0 < limit G :=
  inv_pos.mpr (sqrt_pos.mpr (G.rising _ G.hp.le))

theorem limiting (G : Exterior) : Critical G 1 (limit G) := by
  refine ⟨one_pos,limit_pos _,?_⟩
  rw [limit,inv_pow,sq_sqrt (G.rising _ G.hp.le).le,inv_mul_cancel₀
    (G.rising _ G.hp.le).ne',one_pow]

theorem Valid.clear (h : Valid G u) : Clear G 1 u (√G.h) := by
  apply Optics.clear
  have e := pow_lt_pow_left₀ h.2 h.1 (show 2 ≠ 0 by decide)
  exact (mul_lt_mul_of_pos_right e (G.rising _ G.hp.le)).trans_eq (limiting G).edge

theorem light_pos (h : √G.h < r) : 0 < G.F (r^2)/r^2 :=
  div_pos (lapse_pos h) (sq_pos_of_pos (radial_pos h))

theorem Clear.below (b : Clear G 1 v a) (l : 0 ≤ u) (h : u ≤ v) : Clear G 1 u a := by
  refine ⟨b.above,fun r p => ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l h 2)
    (light_pos (b.above.trans_lt p)).le) (b.gap _ p)

theorem Clear.turn (b : Clear G 1 v a) : ContinuousOn (turnRate G v) (Ioi a) := by
  apply ContinuousOn.div₀ _ b.good.regular (fun _ p => (b.positive p).ne')
  exact continuousOn_const.div (continuousOn_id.pow 2) fun _ p =>
    pow_ne_zero 2 (radial_pos (b.above.trans_lt p)).ne'

theorem Clear.delay (b : Clear G 1 v a) : ContinuousOn (delayRate G v) (Ioi a) := by
  apply ContinuousOn.div₀ _ b.good.regular (fun _ p => (b.positive p).ne')
  intro x p
  have z := b.above.trans_lt p
  exact (continuousAt_const.div (G.radial_derivatives (inside z).le).1.continuousAt
    (lapse_pos z).ne').continuousWithinAt

theorem turn_strict (p : √G.h < r) (h : Valid G u) (k : Valid G v) (w : u < v) :
    turnRate G u r < turnRate G v r := by
  have y : speed G 1 v r ≤ speed G 1 u r := by
    apply sqrt_le_sqrt
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h.1 w.le 2) (light_pos p).le) _
  have a := sq_pos_of_pos (radial_pos p)
  exact (div_lt_div_of_pos_right (div_lt_div_of_pos_right w a) (h.clear.positive p)).trans_le
    (div_le_div_of_nonneg_left (div_nonneg k.1 a.le) (k.clear.positive p) y)

theorem support_strict (p : √G.h < r) (h : Valid G u) (k : Valid G v) (w : u ≠ v) :
    delayRate G u r - u * turnRate G u r < delayRate G v r - u * turnRate G v r := by
  have a := radial_pos p
  have y := lapse_pos p
  have d := h.clear.positive p
  have e := k.clear.positive p
  have g := h.clear.square p
  have j := k.clear.square p
  simp only [one_pow,potential] at g j
  have z : 0 < 1 - u*v*(G.F (r^2)/r^2) - speed G 1 u r * speed G 1 v r := by
    linarith only [g,j,sq_nonneg (speed G 1 u r - speed G 1 v r),
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr w)) (light_pos p)]
  rw [show delayRate G u r-u*turnRate G u r = speed G 1 u r/G.F (r^2) by
    unfold delayRate turnRate
    field_simp at g ⊢
    linarith only [g]]
  unfold delayRate turnRate
  field_simp at z ⊢
  linarith only [z]

end
end Theory.EventGeometry.Spherical.Optics
