import Mathlib
import math.Irreducible

/-!
# The radial coordinate in the Kruskal extension

Write R for the Schwarzschild radius and x = r/R. In null coordinates
U,V the relation is (x−1)exp(x) = −UV. We construct the unique positive
branch, including both horizons and the bifurcation sphere.
-/

namespace Theory.KruskalRadius
noncomputable section
open Real Set Filter Topology
open scoped ContDiff

def relation (x : ℝ) := (x - 1) * exp x

theorem slope (x : ℝ) : HasStrictDerivAt relation (x * exp x) x := by
  have h : HasStrictDerivAt (fun s : ℝ => s - 1) 1 x := (hasStrictDerivAt_id x).sub_const 1
  convert h.mul (Real.hasStrictDerivAt_exp x)
    using 1 <;> first | rfl | ring

theorem increasing : StrictMonoOn relation (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold relation; fun_prop)
  rw [interior_Ici]
  intro x hx
  rw [(slope x).hasDerivAt.deriv]
  exact mul_pos hx (exp_pos _)

theorem at_zero : relation 0 = -1 := by simp [relation]
theorem at_one : relation 1 = 0 := by simp [relation]

theorem range {x : ℝ} (hx : 0 < x) : -1 < relation x :=
  by rw [← at_zero]; exact increasing self_mem_Ici hx.le hx

theorem solve {z : ℝ} (hz : -1 < z) : ∃ x, 0 < x ∧ relation x = z := by
  have h : z ≤ relation (z + 2) := by
    rw [relation]
    have ha : 1 ≤ exp (z + 2) := one_le_exp_iff.mpr (by linarith)
    nlinarith
  have hm : z ∈ Icc (relation 0) (relation (z + 2)) := ⟨by rw [at_zero]; exact hz.le, h⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ z + 2 by linarith)
    (f := relation) (by unfold relation; fun_prop) hm
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, he⟩
  rintro rfl
  rw [at_zero] at he
  exact hz.ne he

def inverse (z : ℝ) := if h : -1 < z then (solve h).choose else 0

theorem pos {z : ℝ} (hz : -1 < z) : 0 < inverse z := by
  rw [inverse, dite_eq_left hz]
  exact (solve hz).choose_spec.1

theorem right {z : ℝ} (hz : -1 < z) : relation (inverse z) = z := by
  rw [inverse, dite_eq_left hz]
  exact (solve hz).choose_spec.2

theorem left {x : ℝ} (hx : 0 < x) : inverse (relation x) = x :=
  increasing.injOn (pos (range hx)).le hx.le (right (range hx))

theorem derivative {z : ℝ} (hz : -1 < z) :
    HasDerivAt inverse (inverse z * exp (inverse z))⁻¹ z := by
  have hp := pos hz
  have h := (slope (inverse z)).to_local_left_inverse
    (mul_pos hp (exp_pos _)).ne' (g := inverse)
    ((eventually_gt_nhds hp).mono fun _ hx => left hx)
  rw [right hz] at h
  exact h.hasDerivAt

theorem smooth : ContDiffOn ℝ ∞ inverse (Ioi (-1)) := by
  have hd : DifferentiableOn ℝ inverse (Ioi (-1)) :=
    fun _ hz => (derivative hz).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa using hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hd, by simp, ?_⟩
    exact ((ih.mul ih.exp).inv fun _ hx =>
      (mul_pos (pos hx) (exp_pos _)).ne').congr fun _ hx => (derivative hx).deriv

abbrev Plane := ℝ × ℝ
def region : Set Plane := {z | z.1 * z.2 < 1}
def argument (z : Plane) := -(z.1 * z.2)
def scale (z : Plane) := inverse (argument z)
def radius (R : ℝ) (z : Plane) := R * scale z

theorem argument_gt {z : Plane} (hz : z ∈ region) : -1 < argument z := neg_lt_neg hz

theorem positive {z : Plane} (hz : z ∈ region) : 0 < scale z := pos (argument_gt hz)

theorem equation {z : Plane} (hz : z ∈ region) :
    (scale z - 1) * exp (scale z) = -(z.1 * z.2) := right (argument_gt hz)

theorem regular {z : Plane} (hz : z ∈ region) : ContDiffAt ℝ ∞ scale z :=
  (smooth.contDiffAt (isOpen_Ioi.mem_nhds (argument_gt hz))).comp z
    (show ContDiffAt ℝ ∞ argument z by unfold argument; fun_prop)

theorem crossing {R : ℝ} (hR : 0 < R) {z : Plane} (hz : z ∈ region) :
    radius R z = R ↔ z.1 = 0 ∨ z.2 = 0 := by
  rw [radius, mul_eq_left₀ hR.ne', ← mul_eq_zero]
  have h := equation hz
  constructor
  · intro e
    simpa [e] using h.symm
  · intro e
    rw [e, neg_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (exp_pos _).ne')

theorem outside {R : ℝ} (hR : 0 < R) {z : Plane} (hz : z ∈ region) :
    R < radius R z ↔ z.1 * z.2 < 0 := by
  have h := increasing.lt_iff_lt (show (1 : ℝ) ∈ Ici 0 by simp)
    (show scale z ∈ Ici 0 from (positive hz).le)
  rw [at_one, show relation (scale z) = _ from equation hz, neg_pos] at h
  simpa only [radius, mul_one] using
    ((mul_lt_mul_iff_right₀ hR).trans h.symm : R * 1 < R * scale z ↔ _)

theorem inside {R : ℝ} (hR : 0 < R) {z : Plane} (hz : z ∈ region) :
    radius R z < R ↔ 0 < z.1 * z.2 := by
  have h := increasing.lt_iff_lt (show scale z ∈ Ici 0 from (positive hz).le)
    (show (1 : ℝ) ∈ Ici 0 by simp)
  rw [at_one, show relation (scale z) = _ from equation hz, neg_neg_iff_pos] at h
  simpa only [radius, mul_one] using
    ((mul_lt_mul_iff_right₀ hR).trans h.symm : R * scale z < R * 1 ↔ _)

/-- Approaching the hyperbola UV = 1 from within the spacetime. -/
theorem center {ι : Type*} {l : Filter ι} {z : ι → Plane}
    (hd : ∀ᶠ i in l, z i ∈ region) (ht : Tendsto (fun i => (z i).1 * (z i).2) l (𝓝 1)) :
    Tendsto (fun i => scale (z i)) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, hd.mono fun _ hi => positive hi⟩
  · intro b hb
    exact hd.mono fun _ hi => hb.trans (positive hi)
  intro b hb
  filter_upwards [hd, ht.neg.eventually (gt_mem_nhds (range hb))] with i hi hi'
  apply (increasing.lt_iff_lt (positive hi).le hb.le).mp
  rw [show relation (scale (z i)) = _ from equation hi]
  exact hi'

end
end Theory.KruskalRadius
