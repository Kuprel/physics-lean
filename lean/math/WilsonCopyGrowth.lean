import math.WilsonCopyWeave
import math.WilsonGrowth

/-!
# The growth of the transport with noise in the copies

This is `math.WilsonGrowth` for the matrices S(g) = J₀(ρ(g)) ⋯ J_{m-1}(ρ(g)) while the action
contains ρ. Only the noise has changed: the copies are independent, and the number a with
(1 + 2N/b)^m = 1 + 2N/a takes the place of b (`Loom.copy_excess`). The reflection positivity of the
limit is used for functions with values in the larger space, in the form `Limit U` for a
representation U on this space with the same normalized trace as ρ.
-/

set_option autoImplicit false

namespace Theory.WilsonCopies
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonLoom
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G Λ Ω N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω]
  {r : ℕ} (T : Loom G Λ Ω r) {m : ℕ} {J : Fin m → Slot N I} {R : Colour G N}
  {S U : Colour G I} {a b : ℝ} [IsProbabilityMeasure P]

variable (J R) in
/-- The transport with noise in the copies as an operator. -/
def Loom.heave (hb : 0 < b) : C(Cell → G,Frob (Λ × I)) →ₗ[ℝ] C(Cell → G,Frob (Λ × I)) :=
  trans (Loom.copy_blur T J R hb) r

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] [Nonempty Λ] [Nonempty Ω] in
theorem Loom.heave_half (hb : 0 < b) {ψ : C(Cell → G,Frob (Λ × I))}
    (h : ψ ∈ Half (Frob (Λ × I))) : Loom.heave T J R hb ψ ∈ Half (Frob (Λ × I)) :=
  (Loom.copy_ahead T J R hb).keep h

omit [Nonempty Λ] [Nonempty Ω] in
/-- The transport makes all parts equally small. -/
theorem Loom.wide_tile (l : Limit U ν β P) {ψ : C(Cell → G,Frob (Λ × I))}
    (hψ : ψ ∈ Half (Frob (Λ × I))) (h k : Λ) : tile P (T.pull S ψ) h k ≤
      (Fintype.card Ω : ℝ)^2 * share2 Λ Ω * ∑ h', ∑ k', tile P ψ h' k' := by
  refine ((T.plain_woven S).amp_part l share2_nonneg T.deck_slab (T.clean_sees S)
    (f := fun _ _ _ _ _ _ => 1) (fun _ _ _ _ _ _ => zero_le_one) (T.clean_norm S) hψ h
      k).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun k' _ => by ring

theorem Loom.wide_low (l : Limit U ν β P) {ψ : C(Cell → G,Frob (Λ × I))}
    (hψ : ψ ∈ Half (Frob (Λ × I))) :
    Low P (T.pull S ψ) (amp (pr P (Frob (Λ × I))) ψ) := fun h k => by
  have a := Loom.wide_tile T (S := S) l hψ h k
  have c := sum_tiles l hψ
  have n0 : 0 ≤ (Fintype.card Λ : ℝ) := Nat.cast_nonneg _
  have p : 0 ≤ (Fintype.card Ω : ℝ)^2 * share2 Λ Ω := mul_nonneg (sq_nonneg _) share2_nonneg
  calc _ ≤ (Fintype.card Λ : ℝ) * ((Fintype.card Ω : ℝ)^2 * share2 Λ Ω *
        (Fintype.card Λ * amp (pr P (Frob (Λ × I))) ψ)) :=
        mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left c p)) n0
    _ = (Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * share2 Λ Ω *
        amp (pr P (Frob (Λ × I))) ψ := by ring
    _ = _ := by rw [share2_card,one_mul]

theorem Loom.wide_amp (l : Limit U ν β P) {ψ : C(Cell → G,Frob (Λ × I))}
    (hψ : ψ ∈ Half (Frob (Λ × I))) :
    amp (pr P (Frob (Λ × I))) (T.pull S ψ) ≤ amp (pr P (Frob (Λ × I))) ψ :=
  (Loom.wide_low T (S := S) l hψ).amp l (T.pull_half hψ)

omit [Nonempty Ω] in
theorem Loom.copy_gap (l : Limit U ν β P) (c : Cabled J R S) (hb : 0 < b)
    (ha : 0 < a) (e : (1 + 2*Fintype.card N/b)^m = 1 + 2*Fintype.card N/a)
    {ψ : C(Cell → G,Frob (Λ × I))}
    (hψ : ψ ∈ Half (Frob (Λ × I))) {x : ℝ} (hx : Low P ψ x) (h k : Λ) :
    tile P ((Loom.heave T J R hb - T.pull S) ψ) h k ≤ share2 Λ Ω * (x / Fintype.card Λ) *
      ∑ h', ∑ k', ∑ ω, ∑ ω', T.excess N a h h' ω k k' ω' := by
  have n0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (((Loom.copy_woven T J R hb).sub (T.plain_woven S)).amp_part l share2_nonneg T.deck_slab
    (fun a₁ c₁ ω a' c' ω' x y s => ?_) (T.excess_nonneg ha) (Loom.copy_excess T c hb e) hψ h
      k).trans ?_
  · change Loom.copy_fuzzy T J R hb a₁ c₁ ω a' c' ω' x - T.clean S a₁ c₁ ω a' c' ω' x = _
    rw [Loom.copy_sees T J R hb a₁ c₁ ω a' c' ω' x y s,T.clean_sees S a₁ c₁ ω a' c' ω' x y s]
    rfl
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun h' _ => Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun ω _ =>
    Finset.sum_le_sum fun ω' _ => ?_
  have t : tile P ψ h' k' ≤ x / Fintype.card Λ := (le_div_iff₀' n0).mpr (hx h' k')
  refine (mul_le_mul_of_nonneg_left t (mul_nonneg share2_nonneg
    (T.excess_nonneg ha h h' ω k k' ω'))).trans_eq ?_
  ring

/-- The noise changes the transport by a small operator for the largest part. -/
theorem Loom.copy_gap_low (l : Limit U ν β P) (c : Cabled J R S) (hb : 0 < b)
    (ha : 0 < a) (e : (1 + 2*Fintype.card N/b)^m = 1 + 2*Fintype.card N/a) {c₀ : ℝ}
    (hc : ∀ h h' ω k k' ω', T.excess N a h h' ω k k' ω' ≤ c₀) {ψ : C(Cell → G,Frob (Λ × I))}
    (hψ : ψ ∈ Half (Frob (Λ × I))) {x : ℝ} (x0 : 0 ≤ x) (hx : Low P ψ x) :
    Low P ((Loom.heave T J R hb - T.pull S) ψ) (c₀ * x) := fun h k => by
  have q := Loom.copy_gap T l c hb ha e hψ hx h k
  have n0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have s : ∑ h', ∑ k', ∑ ω, ∑ ω', T.excess N a h h' ω k k' ω' ≤
      (Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * c₀ := by
    refine (Finset.sum_le_sum fun h' _ => Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun ω _ =>
      Finset.sum_le_sum fun ω' _ => hc h h' ω k k' ω').trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have p : 0 ≤ share2 Λ Ω * (x / Fintype.card Λ) := mul_nonneg share2_nonneg (div_nonneg x0 n0.le)
  calc _ ≤ (Fintype.card Λ : ℝ) * (share2 Λ Ω * (x / Fintype.card Λ) *
        ((Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * c₀)) :=
        mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left s p)) n0.le
    _ = (Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2 * share2 Λ Ω * (c₀ * x) := by field_simp
    _ = _ := by rw [share2_card,one_mul]

/-- After one more transport only the mean effect of the noise counts. -/
theorem Loom.copy_defect (l : Limit U ν β P) (c : Cabled J R S) (hb : 0 < b)
    (ha : 0 < a) (e : (1 + 2*Fintype.card N/b)^m = 1 + 2*Fintype.card N/a)
    {ψ : C(Cell → G,Frob (Λ × I))}
    (hψ : ψ ∈ Half (Frob (Λ × I))) {x : ℝ} (hx : Low P ψ x) :
    Low P (T.pull S ((Loom.heave T J R hb - T.pull S) ψ)) (T.defect N a * x) := fun h k => by
  have n0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have m0 : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have mm : (Loom.heave T J R hb - T.pull S) ψ ∈ Half (Frob (Λ × I)) :=
    (Half (Frob (Λ × I))).sub_mem (Loom.heave_half T hb hψ) (T.pull_half hψ)
  have q := Loom.wide_tile T (S := S) l mm h k
  have s := Finset.sum_le_sum fun h' (_ : h' ∈ Finset.univ) =>
    Finset.sum_le_sum fun k' (_ : k' ∈ Finset.univ) => Loom.copy_gap T l c hb ha e hψ hx h' k'
  simp only [← Finset.mul_sum] at s
  have p : 0 ≤ (Fintype.card Ω : ℝ)^2 * share2 Λ Ω := mul_nonneg (sq_nonneg _) share2_nonneg
  have w : share2 Λ Ω = ((Fintype.card Λ : ℝ)^2 * (Fintype.card Ω : ℝ)^2)⁻¹ :=
    eq_inv_of_mul_eq_one_right share2_card
  calc _ ≤ (Fintype.card Λ : ℝ) * ((Fintype.card Ω : ℝ)^2 * share2 Λ Ω * (share2 Λ Ω *
        (x / Fintype.card Λ) * ∑ h, ∑ k, ∑ h', ∑ k', ∑ ω, ∑ ω', T.excess N a h h' ω k k' ω')) :=
        mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left s p)) n0.le
    _ = _ := by
      rw [Loom.defect,w]
      field_simp

/-- **The growth of the noisy transport.** -/
theorem Loom.copy_grow (l : Limit U ν β P) (c : Cabled J R S) (hb : 0 < b)
    (ha : 0 < a) (e : (1 + 2*Fintype.card N/b)^m = 1 + 2*Fintype.card N/a)
    {s δ : ℝ} (hs : 3/4 ≤ s) (δ0 : 0 ≤ δ)
    (hδ : T.defect N a ≤ δ) (δ1 : δ ≤ 1/100)
    (hc : ∀ h h' ω k k' ω', T.excess N a h h' ω k k' ω' ≤ 1/4)
    (con : ∀ ψ : C(Cell → G,Frob (Λ × I)), Pair R (Frob (Λ × I)) ψ →
      amp (pr P (Frob (Λ × I))) (T.pull S ψ) ≤ s * amp (pr P (Frob (Λ × I))) ψ)
    {u : C(Cell → G,Frob (Λ × I))} (hu : Pair R (Frob (Λ × I)) u) :
    ∃ K, 0 ≤ K ∧ ∀ M,
      amp (pr P (Frob (Λ × I))) (((Loom.heave T J R hb)^M) u) ≤ K * (s + 3*δ)^M := by
  let A := amp (pr P (Frob (Λ × I)))
  let q := s + 3*δ
  have q1 : 3/4 ≤ q := by change 3/4 ≤ s + 3*δ; linarith only [hs,δ0]
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) q1
  let φ (M : ℕ) := ((Loom.heave T J R hb)^M) u
  have succ (M : ℕ) : φ (M+1) = Loom.heave T J R hb (φ M) := by
    change ((Loom.heave T J R hb)^(M+1)) u = _
    rw [pow_succ']
    rfl
  have mem (M : ℕ) : Pair R (Frob (Λ × I)) (φ M) := by
    induction M with
    | zero => exact hu
    | succ M ih => rw [succ]; exact Loom.copy_pair T J R hb ih
  have half (M : ℕ) : φ M ∈ Half (Frob (Λ × I)) := pair_half (mem M)
  have pos : ∀ x ∈ Half (G := G) (Frob (Λ × I)), 0 ≤ pr P (Frob (Λ × I)) x x :=
    fun x hx => l.pr_pos hx
  have gapm {ψ : C(Cell → G,Frob (Λ × I))} (h : ψ ∈ Half (Frob (Λ × I))) :
      (Loom.heave T J R hb - T.pull S) ψ ∈ Half (Frob (Λ × I)) :=
    (Half (Frob (Λ × I))).sub_mem (Loom.heave_half T hb h) (T.pull_half h)
  have cut (ψ : C(Cell → G,Frob (Λ × I))) :
      Loom.heave T J R hb ψ = T.pull S ψ + (Loom.heave T J R hb - T.pull S) ψ := by
    rw [LinearMap.sub_apply,add_sub_cancel]
  obtain ⟨x0,p0,h0⟩ := exists_low (P := P) (φ 0)
  obtain ⟨x1,p1,h1⟩ := exists_low (P := P) (φ 1)
  let K := x0 + x1 + A (T.pull S (φ 0))
  have a0 : 0 ≤ A (T.pull S (φ 0)) := amp_nonneg _
  have K0 : 0 ≤ K := by positivity
  have main (M : ℕ) : A (T.pull S (φ M)) ≤ K * q^M ∧ Low P (φ M) (3 * (K * q^M)) ∧
      Low P (φ (M+1)) (3 * (K * q^(M+1))) := by
    induction M with
    | zero =>
      rw [pow_zero,mul_one,zero_add,pow_one]
      refine ⟨le_add_of_nonneg_left (by positivity),h0.mono ?_,h1.mono ?_⟩
      · linarith only [show K = x0 + x1 + A (T.pull S (φ 0)) from rfl,p0,p1,a0]
      have := mul_le_mul_of_nonneg_left q1 K0
      linarith only [this,show K = x0 + x1 + A (T.pull S (φ 0)) from rfl,p0,p1,a0]
    | succ M ih =>
      obtain ⟨i1,i2,i3⟩ := ih
      have Q0 : 0 ≤ K * q^M := by positivity
      have d := (Loom.copy_defect T l c hb ha e (half M) i2).mono
        (mul_le_mul_of_nonneg_right hδ (mul_nonneg (by norm_num) Q0))
      have dm := T.pull_half (R := S) (gapm (half M))
      have pm := T.pull_half (R := S) (half M)
      have pp := T.pull_half (R := S) pm
      have e1 : T.pull S (φ (M+1)) =
          T.pull S (T.pull S (φ M)) + T.pull S ((Loom.heave T J R hb - T.pull S) (φ M)) := by
        rw [succ,cut,map_add]
      refine ⟨?_,i3,?_⟩
      · rw [e1]
        refine (amp_add l.pr_symm pos pp dm).trans ?_
        have t1 := con _ (Loom.clean_pair T c (mem M))
        have t2 := d.amp l dm
        have t3 : s * A (T.pull S (φ M)) ≤ s * (K * q^M) :=
          mul_le_mul_of_nonneg_left i1 (by linarith only [hs])
        rw [pow_succ]
        change amp _ (T.pull S (T.pull S (φ M))) ≤ s * A (T.pull S (φ M)) at t1
        have e' : K * (q^M * q) = s * (K * q^M) + δ * (3 * (K * q^M)) := by
          change K * (q^M * (s + 3*δ)) = _
          ring
        rw [e']
        exact add_le_add (t1.trans t3) t2
      have e2 : φ (M+1+1) = T.pull S (T.pull S (φ M)) +
          T.pull S ((Loom.heave T J R hb - T.pull S) (φ M)) +
            (Loom.heave T J R hb - T.pull S) (φ (M+1)) := by
        rw [succ (M+1),cut (φ (M+1)),e1]
      have Q1 : 0 ≤ 3 * (K * q^(M+1)) := by positivity
      have g := Loom.copy_gap_low T l c hb ha e hc (half (M+1)) Q1 i3
      have w := ((Loom.wide_low T (S := S) l pm).add l pp dm d).add l
        ((Half (Frob (Λ × I))).add_mem pp dm) (gapm (half (M+1))) g
      rw [e2]
      refine w.mono ?_
      have z : 1 + 3*δ + 3/4*q ≤ 3*q^2 := by nlinarith only [q1,δ1]
      have := mul_le_mul_of_nonneg_left z Q0
      have e3 : q^(M+1) = q^M * q := pow_succ q M
      have e4 : q^(M+1+1) = q^M * q^2 := by ring
      rw [e3,e4]
      change A (T.pull S (φ M)) + _ + _ ≤ _
      linarith only [this,i1]
  refine ⟨3*K,by positivity,fun M => ?_⟩
  refine ((main M).2.1.amp l (half M)).trans_eq ?_
  change 3 * (K * q^M) = 3 * K * q^M
  ring

end

end
end Theory.WilsonCopies
