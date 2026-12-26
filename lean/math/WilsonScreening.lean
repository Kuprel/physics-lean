import math.WilsonDipole
import math.WilsonPotential

/-!
# No confinement of screened charges, at any coupling

Let P be any infinite-volume limit of the Wilson theory on ℤ^d, d ≥ 3, with a compact gauge group G,
a unitary representation ρ in the action and any β > 0. Let S be any unitary representation of G
which has a screen (`Screen`): a local observable, not zero everywhere, with one static charge of S
and no other charge. Then

* all mean Wilson loops of S are positive (`Screen.loops_pos`);
* the static potential V(r) = lim -log W(r,T)/T of two charges of S exists (`Screen.tendsto`) and
  is bounded in r (`Screen.bounded`);
* so the string tension of S is zero (`Screen.tension_zero`).

This theorem is not new. H. G. Evertz, K. Jansen, H. A. Kastrup, K. Fredenhagen and M. Marcu,
Phys. Lett. B 194 (1987) 277, prove a perimeter law by oblique reflection positivity. They state
its extension to charges which are screened by functions of the gauge field. This includes adjoint
loops in pure gauge theory. The proof here is different: it uses the decay of strings
(`math.WilsonTwoDecay`). It gives only the bounded potential, not the perimeter law.

`math.WilsonScreens` has the defining representation of SO(3) as an example, and
`math.WilsonAdjoint` has the adjoint representation. The bound depends on β, and its size is not
estimated.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCharge Theory.WilsonTension Theory.WilsonRail
open Theory.WilsonPotential
noncomputable section

section
variable [Extra] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  {R : Colour G N} {S : Colour G I} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {β : ℝ} {P : Measure (Cell → G)} {E : Finset Cell} {B : (Cell → G) → Matrix I I ℂ}

/-- **All Wilson loops of a screened charge are positive.** -/
theorem Screen.loops_pos (s : Screen R S E B) (h : Limit R ν β P) (hb : 0 < β) (r T : ℕ) :
    0 < mean S P r T := by
  obtain ⟨κ,κ0,m₀,H⟩ := s.wide h hb
  let m := max m₀ r
  let q := 2*(2*m+1)+1
  have rq : r ≤ q := by
    have : r ≤ m := le_max_right _ _
    change r ≤ 2*(2*m+1)+1
    omega
  have F := h.loops_form S hb.le q
  have p : 0 < mean S P q 1 := by
    refine (F.nonneg 1).lt_of_ne' fun z => ?_
    refine absurd (H m (le_max_left _ _) 0 0 le_rfl le_rfl ?_) (not_le.mpr κ0)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_mul]
    exact (h.loops_anti S hb.le q (show 1 ≤ 2*n by omega)).trans z.le
  have a := F.power (h.loops_zero S q) T 1
  rw [mul_one,h.loops_symm S q T] at a
  rw [h.loops_symm S r T]
  exact ((pow_pos p T).trans_le a).trans_le (h.loops_anti S hb.le T rq)

variable (s : Screen R S E B) (h : Limit R ν β P) (hb : 0 < β)
include s h hb

/-- The energy per unit of time decreases with the time. -/
theorem Screen.slope_le (r : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    -Real.log (mean S P r b) / b ≤ -Real.log (mean S P r a) / a := by
  have pa := s.loops_pos h hb r a
  have k := Real.log_le_log (pow_pos pa b)
    ((h.loops_form S hb.le r).roots (h.loops_zero S r) hab)
  rw [Real.log_pow,Real.log_pow] at k
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have b0 : (0:ℝ) < b := by exact_mod_cast ha.trans hab
  rw [div_le_div_iff₀ b0 a0]
  linarith only [k]

theorem Screen.log_nonneg (r T : ℕ) : 0 ≤ -Real.log (mean S P r T) :=
  neg_nonneg.mpr (Real.log_nonpos (s.loops_pos h hb r T).le (h.loops_le S r T))

theorem Screen.slope_bound (r : ℕ) :
    BddBelow (Set.range fun T : ℕ => -Real.log (mean S P r (T+1)) / ((T+1 : ℕ) : ℝ)) :=
  ⟨0,Set.forall_mem_range.mpr fun _ => div_nonneg (s.log_nonneg h hb _ _) (Nat.cast_nonneg _)⟩

/-- **The static potential of a screened charge is a limit.** -/
theorem Screen.tendsto (r : ℕ) :
    Tendsto (fun T : ℕ => -Real.log (mean S P r T) / T) atTop (𝓝 (potential S P r)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_atTop_ciInf (fun a b l => s.slope_le h hb r (by omega) (by omega))
    (s.slope_bound h hb r)

/-- The loops decay at least like the potential. -/
theorem Screen.loops_exp (r T : ℕ) : mean S P r T ≤ Real.exp (-(potential S P r * T)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [h.loops_zero S]
    simp
  obtain ⟨T,rfl⟩ := Nat.exists_eq_add_of_le' hT
  have a : potential S P r ≤ -Real.log (mean S P r (T+1)) / ((T+1 : ℕ) : ℝ) :=
    ciInf_le (s.slope_bound h hb r) T
  rw [le_div_iff₀ (by positivity)] at a
  rw [← Real.log_le_iff_le_exp (s.loops_pos h hb _ _)]
  linarith only [a]

/-- The potential does not decrease with the distance. -/
theorem Screen.potential_mono : Monotone (potential S P) := fun a b l =>
  ciInf_mono (s.slope_bound h hb a) fun T => by
    refine div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (s.loops_pos h hb _ _) ?_))
      (Nat.cast_nonneg _)
    rw [h.loops_symm S b,h.loops_symm S a]
    exact h.loops_anti S hb.le _ l

/-- **The static potential of a screened charge is bounded, at every β > 0.** -/
theorem Screen.bounded : ∃ C : ℝ, ∀ r, potential S P r ≤ C := by
  obtain ⟨κ,κ0,m₀,H⟩ := s.wide h hb
  refine ⟨-(2 * Real.log κ),fun r => ?_⟩
  let m := max m₀ r
  let q := 2*(2*m+1)+1
  have rq : r ≤ q := by
    have : r ≤ m := le_max_right _ _
    change r ≤ 2*(2*m+1)+1
    omega
  refine (s.potential_mono h hb rq).trans ?_
  set V := potential S P q
  have k := H m (le_max_left _ _) (Real.exp (-V/2)) 1 (Real.exp_pos _).le zero_le_one
    (Eventually.of_forall fun n => by
      refine (s.loops_exp h hb q (2*n)).trans_eq ?_
      rw [one_mul,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring)
  have l := (Real.log_le_iff_le_exp κ0).mpr k
  linarith only [l]

/-- **The string tension of a screened charge is zero, at every β > 0.** -/
theorem Screen.tension_zero : tension S P = 0 := by
  have r0 (r T : ℕ) : 0 ≤ rate S P r T := div_nonneg (s.log_nonneg h hb _ _) (by positivity)
  have b : BddBelow (Set.range fun p : ℕ × ℕ => rate S P (p.1+1) (p.2+1)) :=
    ⟨0,by rintro _ ⟨p,rfl⟩; exact r0 _ _⟩
  refine le_antisymm ?_ (le_ciInf fun _ => r0 _ _)
  obtain ⟨C,hC⟩ := s.bounded h hb
  have k (r : ℕ) : tension S P * ((r+1 : ℕ) : ℝ) ≤ C := by
    refine le_trans (le_ciInf fun T => ?_) (hC (r+1))
    have a : tension S P ≤ rate S P (r+1) (T+1) := ciInf_le b (r,T)
    have r1 : (0:ℝ) < ((r+1 : ℕ) : ℝ) := by positivity
    have t1 : (0:ℝ) < ((T+1 : ℕ) : ℝ) := by positivity
    rw [rate,le_div_iff₀ (mul_pos r1 t1)] at a
    rw [le_div_iff₀ t1]
    linarith only [a]
  by_contra! t
  obtain ⟨n,hn⟩ := exists_nat_gt (C / tension S P)
  rw [div_lt_iff₀ t] at hn
  have a := k n
  push_cast at a
  nlinarith only [a,hn,t]

end

end
end Theory.WilsonScreening
