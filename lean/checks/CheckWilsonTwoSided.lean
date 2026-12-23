import math.WilsonNear
import math.WilsonPotential
import math.UnitaryGenerators

set_option autoImplicit false
open MeasureTheory Real Filter Topology

/-! The mean Wilson loop and the static potential at weak coupling up to constants, for SU(n) and
U(n) in the defining representation, with the axioms they use. The definitions behind the statements are displayed in
`CheckWilsonPerimeter`. A limit exists at every β (`Theory.WilsonInfinite.exists_limit`). -/

namespace Final
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonStrongCoupling Theory.WilsonTension Theory.SpecialColour Theory.UnitaryGenerators
open Theory.WilsonPotential

theorem casimir_half {n : ℕ} (hn : 2 ≤ n) :
    0 < (n:ℝ) - 1 ∧ (n:ℝ) - 1 ≤ Fintype.card (Fin n) ∧
      1/2 ≤ ((n:ℝ) - 1) / Fintype.card (Fin n) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [Fintype.card_fin]
  refine ⟨by linarith,by linarith,?_⟩
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **SU(n) on ℤ³, n ≥ 2.** For all β > 0 and all loops with the sides T ≤ r, the loss 1 - W lies
between two constants times min(1, (n²/β) r (1 + log T)). -/
theorem special_three (n : ℕ) [NeZero n] (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) {r T : ℕ}
    (hT : 1 ≤ T) (hr : T ≤ r) (P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n)) :
    letI : Extra := ⟨0⟩
    Limit (defining n) (haar n) β P →
      1/15680 * min 1 ((n:ℝ)^2/β * r * (1 + log T)) ≤ 1 - mean (defining n) P r T ∧
      1 - mean (defining n) P r T ≤ 23040000 * min 1 ((n:ℝ)^2/β * r * (1 + log T)) := by
  let _ : Extra := ⟨0⟩
  intro h
  obtain ⟨c0,c1,c2⟩ := casimir_half hn
  have k := h.two_sided_plane rfl (Theory.UnitaryGenerators.special n) c0 c1 hβ hT hr
  rw [Fintype.card_fin] at k c2
  have m0 : 0 ≤ min 1 ((n:ℝ)^2/β * r * (1 + log T)) := by
    have := log_natCast_nonneg T
    positivity
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ m0) k.1,k.2⟩
  linarith

/-- **SU(n) on ℤ^(D+3) with D ≥ 1, n ≥ 2.** For all β > 0 and all loops with the sides T ≤ r, the
loss 1 - W lies between two constants times min(1, (n²/β) r). -/
theorem special (D n : ℕ) (hD : 0 < D) [NeZero n] (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) {r T : ℕ}
    (hT : 1 ≤ T) (hr : T ≤ r) (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n)) :
    letI : Extra := ⟨D⟩
    Limit (defining n) (haar n) β P →
      1/(32*((D:ℝ)+2)) * min 1 ((n:ℝ)^2/β * r) ≤ 1 - mean (defining n) P r T ∧
      1 - mean (defining n) P r T ≤ 7840000 * min 1 ((n:ℝ)^2/β * r) := by
  let _ : Deep := { D := D, pos := hD }
  intro h
  obtain ⟨c0,c1,c2⟩ := casimir_half hn
  have k := Limit.two_sided (P := P) (Theory.UnitaryGenerators.special n) c0 c1 h hβ hT hr
  rw [Fintype.card_fin] at k c2
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) k.1,k.2⟩
  change 1/(32*((D:ℝ)+2)) ≤ ((n:ℝ)-1)/n / (16*((D:ℝ)+2))
  have e : 1/(32*((D:ℝ)+2)) = 1/2/(16*((D:ℝ)+2)) := by
    rw [div_div]
    congr 1
    ring
  rw [e]
  exact div_le_div_of_nonneg_right c2 (by positivity)

/-- **U(n) on ℤ³.** The same with the lower constant 1/7840. -/
theorem unitary_three (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 < β) {r T : ℕ}
    (hT : 1 ≤ T) (hr : T ≤ r) (P : Measure ((Fin 3 → ℤ) × Fin 3 → UN n)) :
    letI : Extra := ⟨0⟩
    Limit (unitaryColour n) (unitaryHaar n) β P →
      1/7840 * min 1 ((n:ℝ)^2/β * r * (1 + log T)) ≤ 1 - mean (unitaryColour n) P r T ∧
      1 - mean (unitaryColour n) P r T ≤ 23040000 * min 1 ((n:ℝ)^2/β * r * (1 + log T)) := by
  let _ : Extra := ⟨0⟩
  intro h
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have k := h.two_sided_plane rfl (Theory.UnitaryGenerators.unitary n) n0 (by rw [Fintype.card_fin]) hβ hT hr
  rw [Fintype.card_fin,div_self n0.ne'] at k
  exact k

/-- **U(n) on ℤ^(D+3) with D ≥ 1.** The same with the lower constant 1/(16(D+2)). -/
theorem unitary (D n : ℕ) (hD : 0 < D) [NeZero n] {β : ℝ} (hβ : 0 < β) {r T : ℕ}
    (hT : 1 ≤ T) (hr : T ≤ r) (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → UN n)) :
    letI : Extra := ⟨D⟩
    Limit (unitaryColour n) (unitaryHaar n) β P →
      1/(16*((D:ℝ)+2)) * min 1 ((n:ℝ)^2/β * r) ≤ 1 - mean (unitaryColour n) P r T ∧
      1 - mean (unitaryColour n) P r T ≤ 7840000 * min 1 ((n:ℝ)^2/β * r) := by
  let _ : Deep := { D := D, pos := hD }
  intro h
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have k := Limit.two_sided (P := P) (Theory.UnitaryGenerators.unitary n) n0
    (by rw [Fintype.card_fin]) h hβ hT hr
  rw [Fintype.card_fin,div_self n0.ne'] at k
  exact k

/-! ## Exponential decay and the static potential -/

/-- **SU(n) on ℤ^(D+3), n ≥ 2.** The perimeter law with an explicit constant, for all β > 0 and all
loops. -/
theorem decay_special (D n : ℕ) [NeZero n] (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) {r : ℕ} (hr : 1 ≤ r)
    (T : ℕ) (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n)) :
    letI : Extra := ⟨D⟩
    Limit (defining n) (haar n) β P →
      mean (defining n) P r T^2 * (1 + ((n:ℝ)-1)/n * ((n:ℝ)^2/β) / (2*((D:ℝ)+2)))^T ≤ 1 := by
  let _ : Extra := ⟨D⟩
  intro h
  have k := Theory.WilsonLoopDecay.decay (Theory.UnitaryGenerators.special n)
    (casimir_half hn).1.le h hβ hr T
  rw [Fintype.card_fin] at k
  exact k

/-- **U(n) on ℤ^(D+3).** -/
theorem decay_unitary (D n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 < β) {r : ℕ} (hr : 1 ≤ r)
    (T : ℕ) (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → UN n)) :
    letI : Extra := ⟨D⟩
    Limit (unitaryColour n) (unitaryHaar n) β P →
      mean (unitaryColour n) P r T^2 * (1 + (n:ℝ)^2/β / (2*((D:ℝ)+2)))^T ≤ 1 := by
  let _ : Extra := ⟨D⟩
  intro h
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have k := Theory.WilsonLoopDecay.decay (Theory.UnitaryGenerators.unitary n) n0.le h hβ hr T
  rw [Fintype.card_fin,div_self n0.ne',one_mul] at k
  exact k

/-- **The static potential of SU(n) on ℤ^(D+3), n ≥ 2.** At every β ≥ 4n² the energies of the loops
converge, and the limit is at least (n²/β)/(16(D+2)). -/
theorem potential_special (D n : ℕ) [NeZero n] (hn : 2 ≤ n) {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) {r : ℕ}
    (hr : 1 ≤ r) (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n)) :
    letI : Extra := ⟨D⟩
    Limit (defining n) (haar n) β P →
      Tendsto (fun T : ℕ => -log (mean (defining n) P r T) / T) atTop
        (𝓝 (potential (defining n) P r)) ∧
      1/(16*((D:ℝ)+2)) * ((n:ℝ)^2/β) ≤ potential (defining n) P r := by
  let _ : Extra := ⟨D⟩
  intro h
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  have small : 4 * ((Fintype.card (Fin n) : ℝ)^2/β) ≤ 1 := by
    rw [Fintype.card_fin,← mul_div_assoc,div_le_one b0]
    exact hβ
  obtain ⟨c0,c1,c2⟩ := casimir_half hn
  refine ⟨potential_tendsto h b0 small r,le_trans ?_
    (potential_low (Theory.UnitaryGenerators.special n) c0.le c1 h b0 small hr)⟩
  rw [Fintype.card_fin] at c2 ⊢
  change 1/(16*((D:ℝ)+2)) * ((n:ℝ)^2/β) ≤ ((n:ℝ)-1)/n * ((n:ℝ)^2/β) / (8*((D:ℝ)+2))
  have m := mul_le_mul_of_nonneg_right c2 (show 0 ≤ (n:ℝ)^2/β by positivity)
  have e : 1/(16*((D:ℝ)+2)) * ((n:ℝ)^2/β) = 1/2 * ((n:ℝ)^2/β) / (8*((D:ℝ)+2)) := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right m (by positivity)

/-- **The static potential of U(n) on ℤ^(D+3).** -/
theorem potential_unitary (D n : ℕ) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) {r : ℕ} (hr : 1 ≤ r)
    (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → UN n)) :
    letI : Extra := ⟨D⟩
    Limit (unitaryColour n) (unitaryHaar n) β P →
      Tendsto (fun T : ℕ => -log (mean (unitaryColour n) P r T) / T) atTop
        (𝓝 (potential (unitaryColour n) P r)) ∧
      1/(8*((D:ℝ)+2)) * ((n:ℝ)^2/β) ≤ potential (unitaryColour n) P r := by
  let _ : Extra := ⟨D⟩
  intro h
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  have small : 4 * ((Fintype.card (Fin n) : ℝ)^2/β) ≤ 1 := by
    rw [Fintype.card_fin,← mul_div_assoc,div_le_one b0]
    exact hβ
  refine ⟨potential_tendsto h b0 small r,le_trans (le_of_eq ?_)
    (potential_low (Theory.UnitaryGenerators.unitary n) n0.le (by rw [Fintype.card_fin]) h b0 small
      hr)⟩
  rw [Fintype.card_fin,div_self n0.ne',one_mul]
  change 1/(8*((D:ℝ)+2)) * ((n:ℝ)^2/β) = (n:ℝ)^2/β / (8*((D:ℝ)+2))
  ring

/-- **Dimension D + 3 ≥ 4.** The potential is at most a constant times n²/β up to distances of the
order β/n². -/
theorem potential_special_flat (D n : ℕ) (hD : 0 < D) [NeZero n] {β : ℝ} (hβ : 0 < β) {r : ℕ}
    (hr : 1 ≤ r) (range : 15680000 * ((n:ℝ)^2/β) * r ≤ 1)
    (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n)) :
    letI : Extra := ⟨D⟩
    Limit (defining n) (haar n) β P →
      potential (defining n) P r ≤ 15680000 * ((n:ℝ)^2/β) := by
  let _ : Deep := { D := D, pos := hD }
  intro h
  have k := potential_flat (R := defining n) (P := P) h hβ hr
  simp only [Fintype.card_fin] at k
  exact k range

/-- **Dimension three.** The potential is at most a constant times (n²/β)(1 + log r), as long as this
number times r is at most one. -/
theorem potential_special_log (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 < β) {r : ℕ} (hr : 1 ≤ r)
    (range : 46080000 * ((n:ℝ)^2/β) * (1 + log r) * r ≤ 1)
    (P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n)) :
    letI : Extra := ⟨0⟩
    Limit (defining n) (haar n) β P →
      potential (defining n) P r ≤ 46080000 * ((n:ℝ)^2/β) * (1 + log r) := by
  let _ : Extra := ⟨0⟩
  intro h
  have k := potential_log h hβ hr
  simp only [Fintype.card_fin] at k
  exact k range

/-! ## The width of the boxes in the string tension bound -/

theorem ratio_low (D : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : 4 * ((D:ℝ)^2+5*D+5)^2 * x ≤ 1) :
    100 * x ≤ 1 := by
  have d0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  have a : (25:ℝ) ≤ ((D:ℝ)^2+5*D+5)^2 := by nlinarith [mul_nonneg d0 d0]
  have b := mul_le_mul_of_nonneg_right a hx
  linarith only [b,h]

/-- **SU(n) on ℤ^(D+3), n ≥ 2.** The loops of the size of the box in `Final.wide` of
`CheckWilsonSharp` are close to one only if (n²/β)(w+1) ≤ (D+2)/12. -/
theorem narrow_special (D n w : ℕ) [NeZero n] (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β)
    (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n)) :
    letI : Extra := ⟨D⟩
    Limit (defining n) (haar n) β P →
      4 * ((D:ℝ)^2+5*D+5)^2 * (1 - mean (defining n) P (w+1) (w+1)) ≤ 1 →
      (n:ℝ)^2/β * (w+1) ≤ ((D:ℝ)+2)/12 := by
  let _ : Extra := ⟨D⟩
  intro h near
  obtain ⟨c0,_,c2⟩ := casimir_half hn
  have k := h.near_side (Theory.UnitaryGenerators.special n) c0 hβ (Nat.le_add_left 1 w)
    (Nat.le_add_left 1 w) (ratio_low D (by linarith [mean_le h (w+1) (w+1)]) near)
  simp only [Fintype.card_fin] at k c2
  change ((n:ℝ)-1)/n * ((n:ℝ)^2/β) * ((w+1 : ℕ) : ℝ) ≤ ((D:ℝ)+2)/24 at k
  push_cast at k
  have m := mul_le_mul_of_nonneg_right c2 (show 0 ≤ (n:ℝ)^2/β * (w+1) by positivity)
  linarith only [k,m]

/-- **SU(n) on ℤ³, n ≥ 2.** Then also (n²/β)(w+1) log(β/n²) ≤ 56. -/
theorem narrow_special_three (n w : ℕ) [NeZero n] (hn : 2 ≤ n) {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β)
    (P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n)) :
    letI : Extra := ⟨0⟩
    Limit (defining n) (haar n) β P →
      100 * (1 - mean (defining n) P (w+1) (w+1)) ≤ 1 →
      (n:ℝ)^2/β * (w+1) * log (1/((n:ℝ)^2/β)) ≤ 56 := by
  let _ : Extra := ⟨0⟩
  intro h near
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  have small : 4 * ((n:ℝ)^2/β) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one b0]
    exact hβ
  have l0 : 0 < (n:ℝ)^2/β := by positivity
  obtain ⟨c0,c1,c2⟩ := casimir_half hn
  have k := h.near_plane rfl (Theory.UnitaryGenerators.special n) c0 c1 b0
    (by simpa only [Fintype.card_fin] using small) (Nat.le_add_left 1 w) near
  simp only [Fintype.card_fin] at k c2
  push_cast at k
  have L : 0 ≤ log (1/((n:ℝ)^2/β)) := log_nonneg (by
    rw [le_div_iff₀ l0]
    linarith only [small,l0])
  have m := mul_le_mul_of_nonneg_right c2
    (show 0 ≤ (n:ℝ)^2/β * (w+1) * log (1/((n:ℝ)^2/β)) by positivity)
  linarith only [k,m]

/-- **U(n) on ℤ^(D+3).** -/
theorem narrow_unitary (D n w : ℕ) [NeZero n] {β : ℝ} (hβ : 0 < β)
    (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → UN n)) :
    letI : Extra := ⟨D⟩
    Limit (unitaryColour n) (unitaryHaar n) β P →
      4 * ((D:ℝ)^2+5*D+5)^2 * (1 - mean (unitaryColour n) P (w+1) (w+1)) ≤ 1 →
      (n:ℝ)^2/β * (w+1) ≤ ((D:ℝ)+2)/24 := by
  let _ : Extra := ⟨D⟩
  intro h near
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have k := h.near_side (Theory.UnitaryGenerators.unitary n) n0 hβ (Nat.le_add_left 1 w)
    (Nat.le_add_left 1 w) (ratio_low D (by linarith [mean_le h (w+1) (w+1)]) near)
  simp only [Fintype.card_fin,div_self n0.ne',one_mul] at k
  push_cast at k
  exact k

/-- **U(n) on ℤ³.** -/
theorem narrow_unitary_three (n w : ℕ) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β)
    (P : Measure ((Fin 3 → ℤ) × Fin 3 → UN n)) :
    letI : Extra := ⟨0⟩
    Limit (unitaryColour n) (unitaryHaar n) β P →
      100 * (1 - mean (unitaryColour n) P (w+1) (w+1)) ≤ 1 →
      (n:ℝ)^2/β * (w+1) * log (1/((n:ℝ)^2/β)) ≤ 28 := by
  let _ : Extra := ⟨0⟩
  intro h near
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  have small : 4 * ((n:ℝ)^2/β) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one b0]
    exact hβ
  have k := h.near_plane rfl (Theory.UnitaryGenerators.unitary n) n0 (by rw [Fintype.card_fin]) b0
    (by simpa only [Fintype.card_fin] using small) (Nat.le_add_left 1 w) near
  simp only [Fintype.card_fin,div_self n0.ne',one_mul] at k
  push_cast at k
  exact k

/-- The potential is the infimum of the energies of the loops. -/
example (R : Colour (SU 2) (Fin 2)) [Extra] (P : Measure (Cell → SU 2)) (r : ℕ) :
    potential R P r = ⨅ T : ℕ, -log (mean R P r (T+1)) / ((T+1 : ℕ) : ℝ) := rfl

/-- The velocities of the generators of SU(n) and U(n) are not empty data: their Casimir sums
fix the constants. -/
example (n : ℕ) : ∑ k, ((Theory.UnitaryGenerators.special n).X k).conjTranspose * (Theory.UnitaryGenerators.special n).X k =
    ((n:ℝ) - 1) • 1 :=
  (Theory.UnitaryGenerators.special n).casimir

end Final

#print axioms Theory.WilsonScore.score_bound
#print axioms Theory.WilsonLoopBound.single
#print axioms Theory.WilsonPlaneFrames.plane
#print axioms Theory.WilsonVacuum.Limit.two_sided_plane
#print axioms Theory.WilsonVacuum.Limit.two_sided
#print axioms Theory.UnitaryGenerators.special
#print axioms Theory.UnitaryGenerators.unitary
#print axioms Final.special_three
#print axioms Final.special
#print axioms Final.unitary_three
#print axioms Final.unitary
#print axioms Theory.WilsonTower.Tower.tower_bound
#print axioms Theory.WilsonLoopDecay.decay_of
#print axioms Theory.WilsonLoopDecay.decay
#print axioms Final.decay_special
#print axioms Final.decay_unitary
#print axioms Final.potential_special
#print axioms Final.potential_unitary
#print axioms Final.potential_special_flat
#print axioms Final.potential_special_log
#print axioms Theory.WilsonVacuum.Limit.near_side
#print axioms Theory.WilsonVacuum.Limit.near_plane
#print axioms Final.narrow_special
#print axioms Final.narrow_special_three
#print axioms Final.narrow_unitary
#print axioms Final.narrow_unitary_three
