import math.EventRadialFinite

/-!
# Evaluating both bounds from the same finite table

Only a positive lower bound on the winding index is needed. No
elapsed time, emitting radius or limiting sequence is supplied.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Matrix Real Set Filter Topology Orbital Optics JacobiEvolution.Coupled

def measuredPeak (p : Snapshot) := fromLong p (Solver.elapsed p)
def upper (p : Snapshot) (m : ℕ) := (4/27+1/(2*π*m)^2)/measuredPeak p

namespace Factor
variable {G : Exterior} (U : Factor G) (n : U.Dominant) (F : Flash G)
variable {p : Snapshot} {δ : ℝ} {m j : ℕ}
include n

theorem measured (a : Seen p (U.site F (U.allows n F)) (U.withMotion F δ j)) (k : Full.Good p) :
    measuredPeak p = U.D F.o * (F.ω+2*π/(U.co F).interval (lap δ j))^2 := by
  obtain ⟨s,_,q⟩ := a.line k
  have l := U.at_receiver F
  rw [U.scaled,Flash.orbit,G.site_q] at q
  rw [measuredPeak,fromLong,a.elapsed_eq k,s,q]
  change (√(U.D F.o * G.A F.x) + _ )^2 = _
  rw [sqrt_mul l.le,sqrt_mul l.le,withMotion,Receiver.gap_eq]
  have c := F.clock_pos
  change (√(U.D F.o)*F.ω + 2*π*(√(U.D F.o)*F.clock)/(F.clock*_))^2 = _
  rw [show 2*π*(√(U.D F.o)*F.clock)/(F.clock*(U.co F).interval (lap δ j)) =
    √(U.D F.o)*(2*π/(U.co F).interval (lap δ j)) by field_simp,← mul_add,mul_pow,sq_sqrt l.le]

theorem finite_table (b : 0 ≤ δ) (v : 0 < m) (l : m ≤ j)
    (a : Seen p (U.site F (U.allows n F)) (U.withMotion F δ j)) (k : Full.Good p) :
    G.area ≤ Spherical.estimate p ∧ G.area < 4*π*upper p m := by
  have u : 0 < 2*π*m := by positivity
  have w : 2*π*m ≤ lap δ j := by
    rw [lap]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (by positivity)).trans
      (le_add_of_nonneg_left b)
  have t := u.trans_le w
  have z : 0 < measuredPeak p := by
    rw [U.measured n F a k]
    have q := U.at_receiver F
    have o := F.omega_pos
    have e := (U.co F).interval_pos t.le
    positivity
  refine ⟨(U.table n F a k).1,?_⟩
  rw [Exterior.area,upper,mul_lt_mul_iff_right₀ (by positivity : 0 < 4*π),lt_div_iff₀ z,
    U.measured n F a k]
  exact (U.finite_bound n F t).trans_le (add_le_add le_rfl
    (one_div_le_one_div_of_le (sq_pos_of_pos u) (pow_le_pow_left₀ u.le w 2)))

theorem late_bounds {Q : Mat} (o : Q*Qᵀ = 1) (b : δ ∈ Icc 0 (2*π)) :
    ∀ᶠ j in atTop, let p := gates (U.site F (U.allows n F)) Q (U.withMotion F δ) j
                   Full.Good p ∧ G.area ≤ Spherical.estimate p ∧ G.area < 4*π*upper p j := by
  filter_upwards [((U.delays F b).1.decode (U.site F (U.allows n F)) o),
    eventually_gt_atTop 0] with j h k
  exact ⟨h.1,U.finite_table n F b.1 k le_rfl ⟨Q,o,rfl⟩ h.1⟩

end Factor
end
end Theory.EventGeometry.Spherical.Radial
