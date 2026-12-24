import math.WilsonBumpMove

/-!
# The recursion for a small change in the gauge of a comb

`rough A R p τ u v w` measures how far the field τ is from a flat field near p, and how far the fields
u, v, w are from τ. In the gauge in which the transports of τ from p along the axes are 1, all four
fields are close to 1 near p (`close`). So the recursion for one level applies, and the change to the
corresponding gauge of the next level is nearly constant near the new site (`advance`).
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ}

/-- The gauge in which the transports from p along the axes are 1. -/
def comb (x : Cell → Uni N) (p v : Axis → ℤ) : Uni N := way x p (v - p)

/-- The distance of τ from a flat field and the distances of u, v, w from τ near p. -/
def rough (A : Finset Axis) (R : ℕ) (p : Axis → ℤ) (τ u v w : Cell → Uni N) : ℝ :=
  ∑ z ∈ brick A R, (∑ c ∈ A, ∑ c' ∈ A, bend τ (p + z) c c' + ∑ c ∈ A,
    (‖(u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
      ‖(v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
        ‖(w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖))

section
variable {R : ℕ} {p : Axis → ℤ} {τ u v w : Cell → Uni N}

theorem bends_nonneg (z : Axis → ℤ) : 0 ≤ ∑ c ∈ A, ∑ c' ∈ A, bend τ z c c' :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => bend_nonneg _ _ _ _

theorem gaps_nonneg (z : Axis → ℤ) : 0 ≤ ∑ c ∈ A,
    (‖(u (z,c) : Matrix N N ℂ) - (τ (z,c) : Matrix N N ℂ)‖ +
      ‖(v (z,c) : Matrix N N ℂ) - (τ (z,c) : Matrix N N ℂ)‖ +
        ‖(w (z,c) : Matrix N N ℂ) - (τ (z,c) : Matrix N N ℂ)‖) := sum_nonneg fun _ _ => by positivity

theorem rough_nonneg : 0 ≤ rough A R p τ u v w :=
  sum_nonneg fun _ _ => add_nonneg (bends_nonneg _) (gaps_nonneg _)

theorem rough_bend {z : Axis → ℤ} (hz : z ∈ brick A R) {c c' : Axis} (hc : c ∈ A) (hc' : c' ∈ A) :
    bend τ (p + z) c c' ≤ rough A R p τ u v w := by
  have a := single_le_sum (f := fun c' => bend τ (p + z) c c') (fun _ _ => bend_nonneg _ _ _ _) hc'
  have b := single_le_sum (f := fun c => ∑ c' ∈ A, bend τ (p + z) c c')
    (fun _ _ => sum_nonneg fun _ _ => bend_nonneg _ _ _ _) hc
  have d := single_le_sum (f := fun z => ∑ c ∈ A, ∑ c' ∈ A, bend τ (p + z) c c' + ∑ c ∈ A,
    (‖(u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
      ‖(v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
        ‖(w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖))
    (fun _ _ => add_nonneg (bends_nonneg _) (gaps_nonneg _)) hz
  exact (a.trans b).trans ((le_add_of_nonneg_right (gaps_nonneg _)).trans d)

theorem rough_gap {z : Axis → ℤ} (hz : z ∈ brick A R) {c : Axis} (hc : c ∈ A) :
    ‖(u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
      ‖(v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
        ‖(w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ ≤ rough A R p τ u v w := by
  have b := single_le_sum (f := fun c =>
    ‖(u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
      ‖(v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
        ‖(w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖)
    (fun _ _ => by positivity) hc
  have d := single_le_sum (f := fun z => ∑ c ∈ A, ∑ c' ∈ A, bend τ (p + z) c c' + ∑ c ∈ A,
    (‖(u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
      ‖(v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ +
        ‖(w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖))
    (fun _ _ => add_nonneg (bends_nonneg _) (gaps_nonneg _)) hz
  exact b.trans ((le_add_of_nonneg_left (bends_nonneg _)).trans d)

theorem comb_shift (x : Cell → Uni N) (p z : Axis → ℤ) :
    way (shift p x) 0 z = way x p (p + z - p) := by
  rw [way_shift,zero_add,add_sub_cancel_left]

theorem comb_close {z : Axis → ℤ} (hz : z ∈ brick A R) {c : Axis} (hc : c ∈ A) :
    ‖((regauge (comb τ p) τ (p + z,c) : Uni N) : Matrix N N ℂ) - 1‖ ≤
      Fintype.card Axis * (2 * R * rough A R p τ u v w) := by
  have a := comb_flat (x := shift p τ) (rough_nonneg (A := A) (R := R) (p := p) (τ := τ) (u := u)
    (v := v) (w := w)) (fun y hy c hc c' hc' => by
      rw [bend_shift,add_comm]
      exact rough_bend hy hc hc') hz hc
  have e : regauge (way (shift p τ) 0) (shift p τ) (z,c) = regauge (comb τ p) τ (p + z,c) := by
    rw [regauge_apply,regauge_apply]
    simp only [comb_shift,comb,shift]
    rw [add_comm z p,add_assoc p z (unit c)]
  rwa [e] at a

theorem gauge_dist (h : (Axis → ℤ) → Uni N) (x y : Cell → Uni N) (e : Cell) :
    ‖((regauge h x e : Uni N) : Matrix N N ℂ) - (regauge h y e : Uni N)‖ =
      ‖(x e : Matrix N N ℂ) - (y e : Matrix N N ℂ)‖ := by
  rw [regauge_apply,regauge_apply,WilsonBend.dist_mul_right,WilsonBend.dist_mul_left]

/-- The factor for the distances from 1. -/
def reach_bound (R : ℕ) : ℝ := Fintype.card Axis * (2 * R) + 1

/-- Near p all fields are close to 1 in the gauge of the comb. -/
theorem close {z : Axis → ℤ} (hz : z ∈ brick A R) {c : Axis} (hc : c ∈ A) :
    ‖((regauge (comb τ p) u (p + z,c) : Uni N) : Matrix N N ℂ) - 1‖ ≤
        reach_bound R * rough A R p τ u v w ∧
      ‖((regauge (comb τ p) v (p + z,c) : Uni N) : Matrix N N ℂ) - 1‖ ≤
        reach_bound R * rough A R p τ u v w ∧
      ‖((regauge (comb τ p) w (p + z,c) : Uni N) : Matrix N N ℂ) - 1‖ ≤
        reach_bound R * rough A R p τ u v w ∧
      ‖((regauge (comb τ p) τ (p + z,c) : Uni N) : Matrix N N ℂ) - 1‖ ≤
        reach_bound R * rough A R p τ u v w := by
  have a := comb_close (p := p) (τ := τ) (u := u) (v := v) (w := w) hz hc
  have b := rough_gap (p := p) (τ := τ) (u := u) (v := v) (w := w) hz hc
  have o := rough_nonneg (A := A) (R := R) (p := p) (τ := τ) (u := u) (v := v) (w := w)
  have one (x : Cell → Uni N) (h : ‖(x (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)‖ ≤
      rough A R p τ u v w) : ‖((regauge (comb τ p) x (p + z,c) : Uni N) : Matrix N N ℂ) - 1‖ ≤
        reach_bound R * rough A R p τ u v w := by
    have t := norm_sub_le_norm_sub_add_norm_sub
      ((regauge (comb τ p) x (p + z,c) : Uni N) : Matrix N N ℂ)
      ((regauge (comb τ p) τ (p + z,c) : Uni N) : Matrix N N ℂ) 1
    rw [gauge_dist] at t
    rw [reach_bound]
    linarith only [t,a,h]
  refine ⟨one u ?_,one v ?_,one w ?_,one τ ?_⟩
  · linarith only [b,norm_nonneg ((v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)),
      norm_nonneg ((w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))]
  · linarith only [b,norm_nonneg ((u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)),
      norm_nonneg ((w (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))]
  · linarith only [b,norm_nonneg ((v (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ)),
      norm_nonneg ((u (p + z,c) : Matrix N N ℂ) - (τ (p + z,c) : Matrix N N ℂ))]
  · rw [sub_self,norm_zero]
    exact o

end

/-- The error of the first differences has an a priori bound. -/
theorem Bump.cap {p : Axis → ℤ} {u v w : Cell → Uni N} {K : Matrix N N ℂ} {r : Cell → ℝ}
    {n ρ s : ℝ} (h : Bump A p u v w K r n ρ s) :
    Bump A p u v w K r n (min ρ ((near A p).card * (4 * √(Fintype.card N)) + 2 * n)) s := by
  refine ⟨h.skew,h.out,h.first,le_min h.rest ?_,h.second⟩
  have a : ∀ e ∈ near A p, ‖(v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K‖ +
      ‖(w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K‖ ≤
        4 * √(Fintype.card N) + 2 * ‖r e • K‖ := fun e _ => by
    have x := norm_sub_le ((v e : Matrix N N ℂ) - (u e : Matrix N N ℂ)) (r e • K)
    have y := norm_add_le ((w e : Matrix N N ℂ) - (u e : Matrix N N ℂ)) (r e • K)
    linarith only [x,y,norm_sub_le_two (v e) (u e),norm_sub_le_two (w e) (u e)]
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [h.first]

end
end Theory.WilsonBump
