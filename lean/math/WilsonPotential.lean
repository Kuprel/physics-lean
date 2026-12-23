import math.WilsonLoopDecay
import math.WilsonTwoSided

/-!
# The static potential at weak coupling

The static potential of two charges at the distance r is V(r) = lim -log W(r,T)/T. By reflection
positivity -log W(r,T)/T decreases in T, so the limit exists (`potential_tendsto`).

Let l = N²/β and let κ = C/N be the normalized Casimir sum of the gauge group. The perimeter law
of `math.WilsonLoopDecay` gives V(r) ≥ κ l/(8(d-1)) for all r ≥ 1 and l ≤ 1/4 (`potential_low`).
The bounds for loops of `math.WilsonPerimeter` give V(r) ≤ c l in every dimension d ≥ 4 as long as
c l r ≤ 1 (`potential_flat`), and V(r) ≤ c l (1 + log r) in every dimension d ≥ 3 as long as
c l r (1 + log r) ≤ 1 (`potential_log`).
-/

set_option autoImplicit false

namespace Theory.WilsonPotential
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonTension Theory.WilsonGenerators
open Theory.WilsonPerimeter Theory.WilsonLoopDecay Theory.WilsonTwoSided
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [MeasurableSpace G]

/-- The static potential at the distance r. -/
def potential (R : Colour G N) (P : Measure (Cell → G)) (r : ℕ) : ℝ :=
  ⨅ T : ℕ, -Real.log (mean R P r (T+1)) / ((T+1 : ℕ) : ℝ)

end

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N]
  [DecidableEq N] [Nonempty N] {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The energy per unit of time decreases with the time. -/
theorem slope_le (h : Limit R ν β P) (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1)
    (r : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    -Real.log (mean R P r b) / b ≤ -Real.log (mean R P r a) / a := by
  have pa := h.mean_pos hb small r a
  have k := Real.log_le_log (pow_pos pa b) ((mean_form h hb.le r).roots (mean_zero h r) hab)
  rw [Real.log_pow,Real.log_pow] at k
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have b0 : (0:ℝ) < b := by exact_mod_cast ha.trans hab
  rw [div_le_div_iff₀ b0 a0]
  linarith only [k]

theorem slope_bound (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (r : ℕ) :
    BddBelow (Set.range fun T : ℕ => -Real.log (mean R P r (T+1)) / ((T+1 : ℕ) : ℝ)) :=
  ⟨0,Set.forall_mem_range.mpr fun _ => div_nonneg (neg_nonneg.mpr
    (Real.log_nonpos (h.mean_pos hb small r _).le (mean_le h r _))) (Nat.cast_nonneg _)⟩

/-- **The potential is a limit.** -/
theorem potential_tendsto (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (r : ℕ) :
    Tendsto (fun T : ℕ => -Real.log (mean R P r T) / T) atTop (𝓝 (potential R P r)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_atTop_ciInf (fun a b l => slope_le h hb small r (by omega) (by omega))
    (slope_bound h hb small r)

/-- Every loop bounds the potential from above. -/
theorem potential_le (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (r : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    potential R P r ≤ -Real.log (mean R P r T) / T := by
  obtain ⟨T,rfl⟩ := Nat.exists_eq_add_of_le' hT
  exact ciInf_le (slope_bound h hb small r) T

/-- **The potential has at least the order of the coupling**, at every distance and in every
dimension d ≥ 3. -/
theorem potential_low (g : Generators R K C) (hC : 0 ≤ C) (hN : C ≤ Fintype.card N)
    (h : Limit R ν β P) (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {r : ℕ}
    (hr : 1 ≤ r) :
    C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) / (8 * (Extra.D + 2)) ≤
      potential R P r := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have k1 : C / Fintype.card N ≤ 1 := (div_le_one n0).mpr hN
  have k0 : 0 ≤ C / Fintype.card N := div_nonneg hC n0.le
  have l0 : 0 < (Fintype.card N : ℝ)^2 / β := by positivity
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  set x := C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) / (2 * (Extra.D + 2)) with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 := by
    rw [hx,div_le_one (by positivity)]
    have := mul_le_mul k1 (show (Fintype.card N : ℝ)^2/β ≤ 1 by linarith only [small,l0]) l0.le
      zero_le_one
    linarith only [this,d0]
  have e : C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) / (8 * (Extra.D + 2)) = x/4 := by
    rw [hx,div_div]
    congr 1
    ring
  have low : x/2 ≤ Real.log (1 + x) := by
    have a := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith only [x0])
    refine le_trans ?_ a
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',inv_le_comm₀ (by linarith only [x0])
      (by linarith only [x1])]
    rw [inv_eq_one_div,div_le_iff₀ (by linarith only [x1])]
    nlinarith only [x0,x1]
  rw [e]
  refine le_ciInf fun T => ?_
  have t0 : (0:ℝ) < ((T+1 : ℕ) : ℝ) := by positivity
  have p := h.mean_pos hb small r (T+1)
  have k := decay g hC h hb hr (T+1)
  rw [← hx] at k
  have q := Real.log_le_log (by positivity) k
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at q
  rw [le_div_iff₀ t0]
  have m := mul_le_mul_of_nonneg_left low t0.le
  push_cast at q m ⊢
  linarith only [q,m]

/-- A small loss of the square loop bounds the potential. -/
theorem potential_square (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {r : ℕ} (hr : 1 ≤ r) {q : ℝ}
    (a : 1 - mean R P r r ≤ q * r) (b : 2 * q * r ≤ 1) : potential R P r ≤ 2 * q := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  refine (potential_le h hb small r hr).trans ?_
  rw [div_le_iff₀ r0]
  have c := log_le (c := 2) (h.mean_pos hb small r r) (mean_le h r r) (by linarith only [a,b])
  linarith only [a,c]

/-- **The potential grows at most logarithmically**, in every dimension d ≥ 3. -/
theorem potential_log (h : Limit R ν β P) (hb : 0 < β) {r : ℕ} (hr : 1 ≤ r)
    (range : 46080000 * ((Fintype.card N : ℝ)^2/β) * (1 + Real.log r) * r ≤ 1) :
    potential R P r ≤ 46080000 * ((Fintype.card N : ℝ)^2/β) * (1 + Real.log r) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have l0 : 0 < (Fintype.card N : ℝ)^2 / β := by positivity
  have L0 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1 := by
    have a : (Fintype.card N : ℝ)^2/β * 1 * 1 ≤ (Fintype.card N : ℝ)^2/β * (1 + Real.log r) * r :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [L0]) l0.le) r1 zero_le_one
        (by positivity)
    linarith only [a,range,l0]
  have k := h.loop_log hb hr le_rfl
  have c := mul_le_mul_of_nonneg_right (clog_log hr)
    (show 0 ≤ (Fintype.card N : ℝ)^2/β * r by positivity)
  refine (potential_square h hb small hr (q := 23040000 * ((Fintype.card N : ℝ)^2/β) *
    (1 + Real.log r)) (by linarith only [k,c]) (by linarith only [range])).trans_eq (by ring)

end

section
variable [Deep]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N]
  [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **The potential is bounded by the coupling** in every dimension d ≥ 4. -/
theorem potential_flat (h : Limit R ν β P) (hb : 0 < β) {r : ℕ} (hr : 1 ≤ r)
    (range : 15680000 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) :
    potential R P r ≤ 15680000 * ((Fintype.card N : ℝ)^2/β) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have l0 : 0 < (Fintype.card N : ℝ)^2 / β := by positivity
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1 := by
    have a := mul_le_mul_of_nonneg_left r1 l0.le
    linarith only [a,range,l0]
  refine (potential_square h hb small hr (q := 7840000 * ((Fintype.card N : ℝ)^2/β))
    ((h.loop_le hb hr le_rfl).trans_eq (by ring)) (by linarith only [range])).trans_eq (by ring)

end
end
end Theory.WilsonPotential
