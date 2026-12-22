import CheckOffsets

/-!
# The exact spatial width of the Wilson increment at large times

The reflected increment has a decreasing negative logarithmic derivative.
Its values at adjacent times determine the limit of that derivative.
The transverse moment identities then identify the coefficient in the
spatial loss, including the case of zero exponential rate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Filter Topology Set Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonJet WilsonForms WilsonForms.Combo

namespace Width
variable {t : Index} {F : V → ℝ} {r : ℝ}

/-- Apply reflection positivity to a time derivative minus a multiple
of the original insertion. Both are placed at half the separation. -/
theorem clock_square (h : Regular t F) (w : PositiveTime t F)
    (p : 0 < r) (q : 0 < F (spine t r)) :
    D t F (spine t r) ^ 2 ≤ F (spine t r) * D t (D t F) (spine t r) := by
  let a := D t F (spine t r) / F (spine t r)
  have v := derived_pos h w (sub (atom (clock t,onRay t (r/2) (half_pos p))) a
    (atom ((((),none),none),onRay t (r/2) (half_pos p))))
  simp only [left,right,atom_pair,derived,kernel,joint,lifted,clock,
    Option.map_some,Option.map_none,op,mirror_axis,add_halves] at v
  change 0 ≤ D t (D t F) (spine t r) - a*D t F (spine t r) -
    a*(D t F (spine t r) - a*F (spine t r)) at v
  rw [show a*F (spine t r) = D t F (spine t r) from div_mul_cancel₀ _ q.ne',
    sub_self,mul_zero,sub_zero] at v
  unfold a at v
  field_simp at v
  linarith only [v]

theorem slope_falls (h : Regular t F) (w : PositiveTime t F)
    (q : ∀ r, 0 < r → 0 < F (spine t r)) :
    AntitoneOn (fun r => -D t F (spine t r) / F (spine t r)) (Ioi 0) := by
  apply WilsonRadial.decreasing (fun r p =>
    (spine_deriv (h.d t) p).neg.div (spine_deriv h p) (q r p).ne')
  intro r p
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  simp only [Pi.neg_apply]
  linarith only [clock_square h w p (q r p)]

end Width

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def incrementSlope (r : ℝ) := change M.radialData.X r / change M.radialData.Y r

def intervalSlope (n : ℕ) := -log (M.level (n+1) / M.level n) / 2

/-- The normalized transverse second moment. -/
def widthCoefficient (n : ℕ) :=
  stamp n * change M.radialData.spatialSecond (stamp n) / M.level n

def widthRatio (n : ℕ) (s : ℝ) := stamp n * M.spatialLoss n s / (s^2*M.level n)

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Width.clock_square
