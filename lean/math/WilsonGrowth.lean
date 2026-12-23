import math.WilsonWeave

/-!
# The growth of the noisy transport

Let B and B̃ be the transports of a loom without and with noise. The noise matters only on common
links of two routes, so B̃ - B is small in the mean over pairs of routes (`Loom.defect`), although
not for every pair. If B has norm at most s on the functions of the slices 0 and 1, then the powers
of B̃ grow at most like (s + 3δ)^M (`Loom.grow`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G Λ Ω N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] {r : ℕ}
  (T : Loom G Λ Ω r) {b : ℝ}

omit [Extra] [DecidableEq Λ] in
theorem share2_card : (Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * share2 Λ Ω = 1 := by
  have n0 : (Fintype.card Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have m0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [share2,share]
  field_simp

variable (N b) in
/-- The mean effect of the noise on two independent routes. -/
def Loom.defect : ℝ := (∑ h, ∑ k, ∑ h', ∑ k', ∑ ω, ∑ ω', T.excess N b h h' ω k k' ω') /
  ((Fintype.card Λ : ℝ)^4 * (Fintype.card Ω : ℝ)^2)

variable [IsProbabilityMeasure P]

/-- The transport without noise as an operator. -/
def Loom.pull (R : Colour G N) : C(Cell → G,Frob (Λ × N)) →ₗ[ℝ] C(Cell → G,Frob (Λ × N)) :=
  trans (T.carry R) r

/-- The transport with noise as an operator. -/
def Loom.push (R : Colour G N) (hb : 0 < b) :
    C(Cell → G,Frob (Λ × N)) →ₗ[ℝ] C(Cell → G,Frob (Λ × N)) := trans (T.blur R hb) r

omit [Nonempty Λ] [Nonempty Ω] in
omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.pull_half {ψ : C(Cell → G,Frob (Λ × N))} (h : ψ ∈ Half (Frob (Λ × N))) :
    T.pull R ψ ∈ Half (Frob (Λ × N)) := (T.plain_ahead R).keep h

omit [Nonempty Λ] [Nonempty Ω] in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.push_half (hb : 0 < b) {ψ : C(Cell → G,Frob (Λ × N))}
    (h : ψ ∈ Half (Frob (Λ × N))) : T.push R hb ψ ∈ Half (Frob (Λ × N)) :=
  (T.noisy_ahead R hb).keep h

omit [Nonempty Λ] [Nonempty Ω] in
omit [Nonempty N] in
/-- The transport makes all parts equally small. -/
theorem Loom.pull_tile (l : Limit R ν β P) {ψ : C(Cell → G,Frob (Λ × N))}
    (hψ : ψ ∈ Half (Frob (Λ × N))) (h k : Λ) : tile P (T.pull R ψ) h k ≤
      (Fintype.card Ω : ℝ)^2 * share2 Λ Ω * ∑ h', ∑ k', tile P ψ h' k' := by
  refine ((T.plain_woven R).amp_part l share2_nonneg T.deck_slab (T.clean_sees R)
    (f := fun _ _ _ _ _ _ => 1) (fun _ _ _ _ _ _ => zero_le_one) (T.clean_norm R) hψ h k).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun k' _ => by ring

omit [Nonempty N] in
theorem Loom.pull_low (l : Limit R ν β P) {ψ : C(Cell → G,Frob (Λ × N))}
    (hψ : ψ ∈ Half (Frob (Λ × N))) :
    Low P (T.pull R ψ) (amp (pr P (Frob (Λ × N))) ψ) := fun h k => by
  have a := T.pull_tile l hψ h k
  have c := sum_tiles l hψ
  have n0 : 0 ≤ (Fintype.card Λ : ℝ) := Nat.cast_nonneg _
  have p : 0 ≤ (Fintype.card Ω : ℝ)^2 * share2 Λ Ω := mul_nonneg (sq_nonneg _) share2_nonneg
  calc _ ≤ (Fintype.card Λ : ℝ) * ((Fintype.card Ω : ℝ)^2 * share2 Λ Ω *
        (Fintype.card Λ * amp (pr P (Frob (Λ × N))) ψ)) :=
        mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left c p)) n0
    _ = (Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * share2 Λ Ω *
        amp (pr P (Frob (Λ × N))) ψ := by ring
    _ = _ := by rw [share2_card,one_mul]

omit [Nonempty N] in
theorem Loom.pull_amp (l : Limit R ν β P) {ψ : C(Cell → G,Frob (Λ × N))}
    (hψ : ψ ∈ Half (Frob (Λ × N))) :
    amp (pr P (Frob (Λ × N))) (T.pull R ψ) ≤ amp (pr P (Frob (Λ × N))) ψ :=
  (T.pull_low l hψ).amp l (T.pull_half hψ)

omit [Nonempty Ω] in
theorem Loom.gap_tile (l : Limit R ν β P) (hb : 0 < b) {ψ : C(Cell → G,Frob (Λ × N))}
    (hψ : ψ ∈ Half (Frob (Λ × N))) {x : ℝ} (hx : Low P ψ x) (h k : Λ) :
    tile P ((T.push R hb - T.pull R) ψ) h k ≤ share2 Λ Ω * (x / Fintype.card Λ) *
      ∑ h', ∑ k', ∑ ω, ∑ ω', T.excess N b h h' ω k k' ω' := by
  have n0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (((T.noisy_woven R hb).sub (T.plain_woven R)).amp_part l share2_nonneg T.deck_slab
    (fun a c ω a' c' ω' x y e => ?_) (T.excess_nonneg hb) (T.fuzzy_near R hb) hψ h k).trans ?_
  · change T.fuzzy R hb a c ω a' c' ω' x - T.clean R a c ω a' c' ω' x = _
    rw [T.fuzzy_sees R hb a c ω a' c' ω' x y e,T.clean_sees R a c ω a' c' ω' x y e]
    rfl
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun h' _ => Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun ω _ =>
    Finset.sum_le_sum fun ω' _ => ?_
  have t : tile P ψ h' k' ≤ x / Fintype.card Λ := (le_div_iff₀' n0).mpr (hx h' k')
  refine (mul_le_mul_of_nonneg_left t (mul_nonneg share2_nonneg
    (T.excess_nonneg hb h h' ω k k' ω'))).trans_eq ?_
  ring

/-- The noise changes the transport by a small operator for the largest part. -/
theorem Loom.gap_low (l : Limit R ν β P) (hb : 0 < b) {c : ℝ}
    (hc : ∀ h h' ω k k' ω', T.excess N b h h' ω k k' ω' ≤ c) {ψ : C(Cell → G,Frob (Λ × N))}
    (hψ : ψ ∈ Half (Frob (Λ × N))) {x : ℝ} (x0 : 0 ≤ x) (hx : Low P ψ x) :
    Low P ((T.push R hb - T.pull R) ψ) (c * x) := fun h k => by
  have a := T.gap_tile l hb hψ hx h k
  have n0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have s : ∑ h', ∑ k', ∑ ω, ∑ ω', T.excess N b h h' ω k k' ω' ≤
      (Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * c := by
    refine (Finset.sum_le_sum fun h' _ => Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun ω _ =>
      Finset.sum_le_sum fun ω' _ => hc h h' ω k k' ω').trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have p : 0 ≤ share2 Λ Ω * (x / Fintype.card Λ) := mul_nonneg share2_nonneg (div_nonneg x0 n0.le)
  calc _ ≤ (Fintype.card Λ : ℝ) * (share2 Λ Ω * (x / Fintype.card Λ) *
        ((Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * c)) :=
        mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left s p)) n0.le
    _ = (Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * share2 Λ Ω * (c * x) := by field_simp
    _ = _ := by rw [share2_card,one_mul]

/-- After one more transport only the mean effect of the noise counts. -/
theorem Loom.defect_low (l : Limit R ν β P) (hb : 0 < b) {ψ : C(Cell → G,Frob (Λ × N))}
    (hψ : ψ ∈ Half (Frob (Λ × N))) {x : ℝ} (hx : Low P ψ x) :
    Low P (T.pull R ((T.push R hb - T.pull R) ψ)) (T.defect N b * x) := fun h k => by
  have n0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have m0 : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have m : (T.push R hb - T.pull R) ψ ∈ Half (Frob (Λ × N)) :=
    (Half (Frob (Λ × N))).sub_mem (T.push_half hb hψ) (T.pull_half hψ)
  have a := T.pull_tile l m h k
  have s := Finset.sum_le_sum fun h' (_ : h' ∈ Finset.univ) =>
    Finset.sum_le_sum fun k' (_ : k' ∈ Finset.univ) => T.gap_tile l hb hψ hx h' k'
  simp only [← Finset.mul_sum] at s
  have p : 0 ≤ (Fintype.card Ω : ℝ)^2 * share2 Λ Ω := mul_nonneg (sq_nonneg _) share2_nonneg
  have e : share2 Λ Ω = ((Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2)⁻¹ :=
    eq_inv_of_mul_eq_one_right share2_card
  calc _ ≤ (Fintype.card Λ : ℝ) * ((Fintype.card Ω : ℝ)^2 * share2 Λ Ω * (share2 Λ Ω *
        (x / Fintype.card Λ) * ∑ h, ∑ k, ∑ h', ∑ k', ∑ ω, ∑ ω', T.excess N b h h' ω k k' ω')) :=
        mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left s p)) n0.le
    _ = _ := by
      rw [Loom.defect,e]
      field_simp

omit [Nonempty Λ] in
omit [T2Space G] [Nonempty N] in
theorem exists_low (ψ : C(Cell → G,Frob (Λ × N))) : ∃ x, 0 ≤ x ∧ Low P ψ x := by
  have t (h k : Λ) := tile_nonneg (P := P) ψ h k
  have n0 : 0 ≤ (Fintype.card Λ : ℝ) := Nat.cast_nonneg _
  refine ⟨Fintype.card Λ * ∑ h, ∑ k, tile P ψ h k,mul_nonneg n0 (Finset.sum_nonneg fun h _ =>
    Finset.sum_nonneg fun k _ => t h k),fun h k => mul_le_mul_of_nonneg_left ?_ n0⟩
  exact (Finset.single_le_sum (f := fun k => tile P ψ h k) (fun k _ => t h k)
    (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun h => ∑ k, tile P ψ h k)
      (fun h _ => Finset.sum_nonneg fun k _ => t h k) (Finset.mem_univ h))

/-- **The growth of the noisy transport.** -/
theorem Loom.grow (l : Limit R ν β P) (hb : 0 < b) {s δ : ℝ} (hs : 3/4 ≤ s) (δ0 : 0 ≤ δ)
    (hδ : T.defect N b ≤ δ) (δ1 : δ ≤ 1/100)
    (hc : ∀ h h' ω k k' ω', T.excess N b h h' ω k k' ω' ≤ 1/4)
    (con : ∀ ψ : C(Cell → G,Frob (Λ × N)), Pair R (Frob (Λ × N)) ψ →
      amp (pr P (Frob (Λ × N))) (T.pull R ψ) ≤ s * amp (pr P (Frob (Λ × N))) ψ)
    {u : C(Cell → G,Frob (Λ × N))} (hu : Pair R (Frob (Λ × N)) u) :
    ∃ K, 0 ≤ K ∧ ∀ M, amp (pr P (Frob (Λ × N))) (((T.push R hb)^M) u) ≤ K * (s + 3*δ)^M := by
  let A := amp (pr P (Frob (Λ × N)))
  let q := s + 3*δ
  have q1 : 3/4 ≤ q := by change 3/4 ≤ s + 3*δ; linarith only [hs,δ0]
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) q1
  let φ (M : ℕ) := ((T.push R hb)^M) u
  have succ (M : ℕ) : φ (M+1) = T.push R hb (φ M) := by
    change ((T.push R hb)^(M+1)) u = _
    rw [pow_succ']
    rfl
  have mem (M : ℕ) : Pair R (Frob (Λ × N)) (φ M) := by
    induction M with
    | zero => exact hu
    | succ M ih => rw [succ]; exact T.noisy_pair R hb ih
  have half (M : ℕ) : φ M ∈ Half (Frob (Λ × N)) := pair_half (mem M)
  have pos : ∀ x ∈ Half (G := G) (Frob (Λ × N)), 0 ≤ pr P (Frob (Λ × N)) x x :=
    fun x hx => l.pr_pos hx
  have gapm {ψ : C(Cell → G,Frob (Λ × N))} (h : ψ ∈ Half (Frob (Λ × N))) :
      (T.push R hb - T.pull R) ψ ∈ Half (Frob (Λ × N)) :=
    (Half (Frob (Λ × N))).sub_mem (T.push_half hb h) (T.pull_half h)
  have cut (ψ : C(Cell → G,Frob (Λ × N))) :
      T.push R hb ψ = T.pull R ψ + (T.push R hb - T.pull R) ψ := by
    rw [LinearMap.sub_apply,add_sub_cancel]
  obtain ⟨x0,p0,h0⟩ := exists_low (P := P) (φ 0)
  obtain ⟨x1,p1,h1⟩ := exists_low (P := P) (φ 1)
  let K := x0 + x1 + A (T.pull R (φ 0))
  have a0 : 0 ≤ A (T.pull R (φ 0)) := amp_nonneg _
  have K0 : 0 ≤ K := by positivity
  have main (M : ℕ) : A (T.pull R (φ M)) ≤ K * q^M ∧ Low P (φ M) (3 * (K * q^M)) ∧
      Low P (φ (M+1)) (3 * (K * q^(M+1))) := by
    induction M with
    | zero =>
      rw [pow_zero,mul_one,zero_add,pow_one]
      refine ⟨le_add_of_nonneg_left (by positivity),h0.mono ?_,h1.mono ?_⟩
      · linarith only [show K = x0 + x1 + A (T.pull R (φ 0)) from rfl,p0,p1,a0]
      have := mul_le_mul_of_nonneg_left q1 K0
      linarith only [this,show K = x0 + x1 + A (T.pull R (φ 0)) from rfl,p0,p1,a0]
    | succ M ih =>
      obtain ⟨i1,i2,i3⟩ := ih
      have Q0 : 0 ≤ K * q^M := by positivity
      have d := (T.defect_low l hb (half M) i2).mono
        (mul_le_mul_of_nonneg_right hδ (mul_nonneg (by norm_num) Q0))
      have dm := T.pull_half (R := R) (gapm (half M))
      have pm := T.pull_half (R := R) (half M)
      have pp := T.pull_half (R := R) pm
      have e1 : T.pull R (φ (M+1)) =
          T.pull R (T.pull R (φ M)) + T.pull R ((T.push R hb - T.pull R) (φ M)) := by
        rw [succ,cut,map_add]
      refine ⟨?_,i3,?_⟩
      · rw [e1]
        refine (amp_add l.pr_symm pos pp dm).trans ?_
        have t1 := con _ (T.plain_pair R (mem M))
        have t2 := d.amp l dm
        have t3 : s * A (T.pull R (φ M)) ≤ s * (K * q^M) :=
          mul_le_mul_of_nonneg_left i1 (by linarith only [hs])
        rw [pow_succ]
        change amp _ (T.pull R (T.pull R (φ M))) ≤ s * A (T.pull R (φ M)) at t1
        have e : K * (q^M * q) = s * (K * q^M) + δ * (3 * (K * q^M)) := by
          change K * (q^M * (s + 3*δ)) = _
          ring
        rw [e]
        exact add_le_add (t1.trans t3) t2
      have e2 : φ (M+1+1) = T.pull R (T.pull R (φ M)) +
          T.pull R ((T.push R hb - T.pull R) (φ M)) + (T.push R hb - T.pull R) (φ (M+1)) := by
        rw [succ (M+1),cut (φ (M+1)),e1]
      have Q1 : 0 ≤ 3 * (K * q^(M+1)) := by positivity
      have g := T.gap_low l hb hc (half (M+1)) Q1 i3
      have w := ((T.pull_low l pm).add l pp dm d).add l
        ((Half (Frob (Λ × N))).add_mem pp dm) (gapm (half (M+1))) g
      rw [e2]
      refine w.mono ?_
      have z : 1 + 3*δ + 3/4*q ≤ 3*q^2 := by nlinarith only [q1,δ1]
      have := mul_le_mul_of_nonneg_left z Q0
      have e3 : q^(M+1) = q^M * q := pow_succ q M
      have e4 : q^(M+1+1) = q^M * q^2 := by ring
      rw [e3,e4]
      change A (T.pull R (φ M)) + _ + _ ≤ _
      linarith only [this,i1]
  refine ⟨3*K,by positivity,fun M => ?_⟩
  refine ((main M).2.1.amp l (half M)).trans_eq ?_
  change 3 * (K * q^M) = 3 * K * q^M
  ring

end

end
end Theory.WilsonLoom
