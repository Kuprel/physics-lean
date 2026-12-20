import math.KitaevBlock

/-!
# From a block inequality to a positive bulk energy

At each position the odd translate of A includes a prefix of parity
operators. Brackets with the full charge are ordinary translates of the
local bracket. The corrections in the local inequalities telescope.
Disjoint odd translates anticommute, so the square of their sum admits
a linear bound in the number of positions.
-/

set_option autoImplicit false

namespace Theory.KitaevBlock
open Matrix Filter Set ManyBitPauli Kitaev KitaevBound KitaevLimit
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator
open Qubit (σx σz)
noncomputable section

variable {n d : ℕ}

/-- Pad with identities on the right and i copies of U on the left, i ≤ d. -/
def move (U : BitMat) (A : Register (n+1)) : (d : ℕ) → ℕ → Register (n+d+1)
  | 0, _ => A
  | d+1, 0 => back (move U A d 0) 1
  | d+1, i+1 => front U (move U A d i)

variable {A : Register (n+1)}

theorem Admissible.move (h : Admissible A) (d i : ℕ) :
    Admissible (KitaevBlock.move σz A d i) := by
  induction d generalizing i with
  | zero => exact h
  | succ d ih => cases i with
    | zero => exact (ih 0).right
    | succ i => exact (ih i).left

theorem move_mono {C D : Register (n+1)} (h : C ≤ D) (d i : ℕ) :
    move 1 C d i ≤ move 1 D d i := by
  induction d generalizing i with
  | zero => exact h
  | succ d ih => cases i with
    | zero => exact back_mono (ih 0)
    | succ i => exact front_mono (ih i)

theorem move_one (n d i : ℕ) :
    move 1 (1 : Register (n+1)) d i = 1 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i <;> simp only [move, ih, back_one, front_one]

theorem move_smul (c : ℝ) (U : BitMat) (A : Register (n+1)) (d i : ℕ) :
    move U (c • A) d i = c • move U A d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i <;> simp only [move, ih, back_smul, front_smul]

theorem move_neg (U : BitMat) (A : Register (n+1)) (d i : ℕ) :
    move U (-A) d i = -move U A d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i <;> simp only [move, ih, back_neg, front_neg]

theorem move_add (U : BitMat) (A C : Register (n+1)) (d i : ℕ) :
    move U (A+C) d i = move U A d i + move U C d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i <;> simp only [move, ih, back_add, front_add]

theorem move_sub (U : BitMat) (A C : Register (n+1)) (d i : ℕ) :
    move U (A-C) d i = move U A d i - move U C d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i <;> simp only [move, ih, back_sub, front_sub]

theorem move_mul (A C : Register (n+1)) (d i : ℕ) :
    move σz A d i * move σz C d i = move 1 (A*C) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i <;> simp only [move, back_mul, front_mul, sz_sq, one_mul, ih]

theorem bracket_move (ha : Admissible A) (α : ℝ) (d i : ℕ) :
    bracket (block (n+d) α) (move σz A d i) = move 1 (bracket (block n α) A) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i with
    | zero => exact ((ha.move d 0).block_right α).trans (congrArg (fun M => back M 1) (ih 0))
    | succ i => exact ((ha.move d i).block_left α).trans (congrArg (front 1) (ih i))

theorem telescope_step (B : Register n) {i d : ℕ} (hi : i < d) :
    move 1 (front 1 B) d i = move 1 (back B 1) d (i+1) := by
  have h (k : ℕ) : back (move 1 (front 1 B) k 0) 1 = front 1 (move 1 (back B 1) k 0) := by
    induction k with
    | zero => exact (front_back 1 1 B).symm
    | succ k ih =>
      simp only [move, ih, front_back]
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => exact h d
    | succ i => rw [move, move, ih (by omega)]

/-! ## Separation of two odd translates -/

/-- Commuting through B conjugates operators on the first j sites by parity. -/
def Pass (j : ℕ) (B : Register n) : Prop :=
  ∀ T : Fin n → BitMat, (∀ i : Fin n, j ≤ i.val → T i = 1) →
    B * piKron T = (parity n * piKron T * parity n) * B

theorem pass_zero (B : Register n) : Pass 0 B := by
  intro T hT
  rw [show T = fun _ => 1 from funext fun i => hT i (Nat.zero_le _),
    piKron_one, mul_one, mul_one, parity_sq, one_mul]

theorem Pass.step {j : ℕ} {B : Register n} (h : Pass j B) :
    Pass (j+1) (front σz B) := by
  intro T ht
  have h' := h (fun i => T i.succ) (fun i hi => ht _ (by simp [hi]))
  rw [front_string, parity_front, front_mul, front_mul, front_mul, front_mul, h']
  rw [mul_assoc _ σz σz, sz_sq, mul_one]

theorem pass_move (A : Register (n+1)) {j d : ℕ} (hj : j ≤ d) :
    Pass j (move σz A d j) := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact pass_zero _
  | succ d ih =>
    cases j with
    | zero => exact pass_zero _
    | succ j => exact (ih (by omega)).step

theorem pad_string (T : Fin (n+1) → BitMat) (d : ℕ) :
    ∃ F : Fin (n+d+1) → BitMat, (∀ i : Fin (n+d+1), n+1 ≤ i.val → F i = 1) ∧
      move σz (piKron T) d 0 = piKron F := by
  induction d with
  | zero => exact ⟨T, fun i hi => by omega, rfl⟩
  | succ d ih =>
    obtain ⟨F, hf, he⟩ := ih
    refine ⟨Fin.snoc F 1, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simp
      | cast j => simpa using hf j
    · rw [move, he, back_string (Fin.snoc F 1)]
      simp

theorem pad_synth (x : Labels (n+1) → ℂ) (d : ℕ) :
    move σz (synth (n+1) x) d 0 =
      ∑ i, x i • move σz (pauliString i) d 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [move, ih, ← back_sum]
    simp only [back_smul, move]

theorem Pass.pad {j d : ℕ} {B : Register (n+d+1)} (hp : Pass j B) (hj : n+1 ≤ j)
    (A : Register (n+1)) :
    B * move σz A d 0 = (parity (n+d+1) * move σz A d 0 * parity (n+d+1)) * B := by
  obtain ⟨x, rfl⟩ := (synth_bijective _).2 A
  rw [pad_synth, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨F, hf, he⟩ := pad_string (n := n) (fun k => Universal.pauli4 (i k)) d
  change move σz (pauliString i) d 0 = piKron F at he
  rw [he, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    hp F (fun k hk => hf k (hj.trans hk))]

theorem far_first (h : Admissible A) {j d : ℕ} (hj : n+1 ≤ j) (hjd : j ≤ d) :
    move σz A d j * move σz A d 0 = -(move σz A d 0 * move σz A d j) := by
  rw [(pass_move A hjd).pad hj, (h.move d 0).anti, neg_mul, mul_assoc,
    parity_sq, mul_one, neg_mul]

theorem far (h : Admissible A) {i j d : ℕ} (hij : i+(n+1) ≤ j) (hjd : j ≤ d) :
    move σz A d j * move σz A d i = -(move σz A d i * move σz A d j) := by
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => exact far_first h (by omega) hjd
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [move, move, front_mul, front_mul, ih (i := i) (j := j) (by omega) (by omega),
          front_neg]

/-! ## A linear upper bound on the square of the sum -/

theorem norm_upper {X : Register n} (hx : Xᴴ = X) :
    X ≤ ‖X‖ • (1 : Register n) := by
  have h := (isHermitian_iff_isSelfAdjoint.mp (show X.IsHermitian from hx)).le_algebraMap_norm_self
  rwa [Algebra.algebraMap_eq_smul_one] at h

theorem square_nonneg {X : Register n} (hx : Xᴴ = X) : 0 ≤ X*X := by
  have h := posSemidef_conjTranspose_mul_self X
  rw [hx] at h
  exact h.nonneg

theorem bracket_upper {X Y : Register n} (hx : Xᴴ = X) (hy : Yᴴ = Y) :
    bracket X Y ≤ X*X + Y*Y := by
  rw [← sub_nonneg, show X*X + Y*Y - bracket X Y = (X-Y)*(X-Y) by
    unfold bracket; noncomm_ring]
  exact square_nonneg (by rw [conjTranspose_sub, hx, hy])

theorem move_upper {X : Register (n+1)} (h : Xᴴ = X) (d i : ℕ) :
    move 1 X d i ≤ ‖X‖ • (1 : Register (n+d+1)) := by
  simpa only [move_smul, move_one] using move_mono (norm_upper h) d i

theorem moved_square_le (ha : Admissible A) (d i : ℕ) :
    move σz A d i * move σz A d i ≤ ‖A*A‖ • (1 : Register (n+d+1)) := by
  rw [move_mul]
  exact move_upper (by rw [conjTranspose_mul, ha.herm]) d i

def rate (A : Register (n+1)) : ℝ :=
  ((2*n+1 : ℕ) : ℝ) * (‖A*A‖ + ‖A*A‖)

theorem row_le (ha : Admissible A) {i d : ℕ} (hi : i ≤ d) :
    ∑ j ∈ Finset.range (d+1), bracket (move σz A d i) (move σz A d j) ≤
      rate A • (1 : Register (n+d+1)) := by
  let near := Finset.Icc (i-n) (i+n)
  let pairs := (Finset.range (d+1)).filter fun j => j ∈ near
  have hc : pairs.card ≤ 2*n+1 := by
    have he : pairs ⊆ near := fun _ hw => (Finset.mem_filter.mp hw).2
    have hz := Finset.card_le_card he
    rw [show near = Finset.Icc (i-n) (i+n) from rfl, Nat.card_Icc] at hz
    omega
  let M := ‖A*A‖ + ‖A*A‖
  calc
    _ ≤ ∑ j ∈ Finset.range (d+1), if j ∈ near then M • (1 : Register (n+d+1)) else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      split
      next =>
        unfold M
        rw [add_smul]
        exact (bracket_upper (ha.move d i).herm (ha.move d j).herm).trans
          (add_le_add (moved_square_le ha d i) (moved_square_le ha d j))
      next h =>
        simp only [near, Finset.mem_Icc] at h
        by_cases h' : j < i
        · exact (bracket_zero (far ha (j := i) (i := j) (by omega) hi)).le
        · rw [bracket, far ha (i := i) (j := j) (by omega) (by omega), add_neg_cancel]
    _ = (pairs.card : ℝ) • (M • (1 : Register (n+d+1))) := by
      rw [← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    _ ≤ _ := by
      rw [smul_smul]
      exact smul_le_smul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by unfold M; positivity))
        PosSemidef.one.nonneg

def total (A : Register (n+1)) (d : ℕ) : Register (n+d+1) :=
  ∑ i ∈ Finset.range (d+1), move σz A d i

theorem total_herm (ha : Admissible A) (d : ℕ) : (total A d)ᴴ = total A d := by
  rw [total, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (ha.move d i).herm

theorem total_square_le (ha : Admissible A) (d : ℕ) :
    total A d * total A d ≤ (((d+1 : ℕ) : ℝ) * rate A) • (1 : Register (n+d+1)) := by
  have h : total A d * total A d + total A d * total A d =
      ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
        bracket (move σz A d i) (move σz A d j) := by
    simp only [bracket, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, total]
  calc
    _ ≤ total A d * total A d + total A d * total A d :=
      le_add_of_nonneg_right (square_nonneg (total_herm ha d))
    _ ≤ ∑ _i ∈ Finset.range (d+1), rate A • (1 : Register (n+d+1)) := by
      rw [h]
      exact Finset.sum_le_sum fun _ hi => row_le ha (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-! ## Summation of the translated local tests -/

def ends (B : Register n) : ℝ := ‖back B 1‖ + ‖-(front 1 B)‖

theorem end_terms (B : Register n) (d : ℕ) :
    ∑ i ∈ Finset.range (d+1), (move 1 (back B 1) d i - move 1 (front 1 B) d i) =
      move 1 (back B 1) d 0 - move 1 (front 1 B) d d := by
  rw [Finset.sum_range_succ]
  have he : ∑ i ∈ Finset.range d, (move 1 (back B 1) d i - move 1 (front 1 B) d i) =
      ∑ i ∈ Finset.range d, (move 1 (back B 1) d i - move 1 (back B 1) d (i+1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [telescope_step B (Finset.mem_range.mp hi)]
  rw [he, Finset.sum_range_sub']
  abel

theorem ends_upper {B : Register n} (hb : Bᴴ = B) (d : ℕ) :
    move 1 (back B 1) d 0 - move 1 (front 1 B) d d ≤ ends B • (1 : Register (n+d+1)) := by
  have h₁ : (back B 1)ᴴ = back B 1 := by rw [back_star, hb, conjTranspose_one]
  have h₂ : (-(front 1 B))ᴴ = -(front 1 B) := by
    rw [conjTranspose_neg, front_star, hb, conjTranspose_one]
  rw [ends, add_smul, sub_eq_add_neg, ← move_neg]
  exact add_le_add (move_upper h₁ d 0) (move_upper h₂ d d)

theorem bracket_total {B : Register n} {α : ℝ} (ha : Admissible A) (hb : Bᴴ = B)
    (ht : Test α A B) (d : ℕ) :
    (2 * (((d+1 : ℕ) : ℝ) - ends B)) • (1 : Register (n+d+1)) ≤
      bracket (block (n+d) α) (total A d) := by
  let Q := block (n+d) α
  have h (i : ℕ) : (2 : ℝ) • (1 : Register (n+d+1)) ≤ bracket Q (move σz A d i) +
      (2 : ℝ) • (move 1 (back B 1) d i - move 1 (front 1 B) d i) := by
    unfold Q
    rw [bracket_move ha]
    simpa only [move_smul, move_one, move_add, move_sub] using move_mono ht d i
  have he := Finset.sum_le_sum (s := Finset.range (d+1)) fun i _ => h i
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum, end_terms] at he
  have hs : ∑ i ∈ Finset.range (d+1), bracket Q (move σz A d i) = bracket Q (total A d) := by
    rw [total, bracket, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rfl
  rw [hs] at he
  have hu := he.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_left (ends_upper hb d)
    (show (0 : ℝ) ≤ 2 by norm_num)))
  rw [mul_sub, mul_comm (2 : ℝ) ((d+1 : ℕ) : ℝ), sub_smul, sub_le_iff_le_add]
  simpa only [smul_smul] using hu

theorem bracket_line (ha : Admissible A) (α : ℝ) (d : ℕ) :
    bracket (lineQ (n+d+2) α) (back (total A d) 1) =
      back (bracket (block (n+d) α) (total A d)) 1 := by
  have hz : prior (n+d) * total A d = -(total A d * prior (n+d)) := by
    rw [total, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (ha.move d i).outgoing
  have hz' : bracket (back (prior (n+d)) σx) (back (total A d) 1) = 0 := by
    apply bracket_zero
    rw [back_mul, back_mul, mul_one, one_mul, hz, back_neg]
  rw [line_back, bracket_add, bracket_scale, hz', smul_zero, add_zero]
  rw [bracket, back_mul, back_mul, one_mul, bracket, back_add]

/-! ## The variational bound -/

theorem energy_lower {Q S : Register n} {a b t e : ℝ} (hq : Qᴴ = Q) (hs : Sᴴ = S)
    (he : Bottom (energy Q) e) (ht : 0 ≤ t)
    (ha : a • (1 : Register n) ≤ bracket Q S) (hb : S*S ≤ b • (1 : Register n)) :
    (t*a - (t*t)*b)/2 ≤ e := by
  have h₁ : (t*a - (t*t)*b) • (1 : Register n) ≤ Q*Q := by
    rw [sub_smul, ← smul_smul, ← smul_smul (t*t)]
    apply le_trans (sub_le_sub (smul_le_smul_of_nonneg_left ha ht)
      (smul_le_smul_of_nonneg_left hb (mul_nonneg ht ht)))
    rw [← sub_nonneg]
    have h : Q*Q - (t • bracket Q S - (t*t) • (S*S)) = (Q - t • S)*(Q - t • S) := by
      simp only [bracket, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        smul_smul, smul_add, smul_sub]
      abel
    rw [h]
    apply square_nonneg
    rw [conjTranspose_sub, conjTranspose_smul, star_trivial, hq, hs]
  have h₂ := smul_le_smul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 1/2 by norm_num)
  obtain ⟨_, ψ, hv, heig⟩ := he
  apply eigen_ge _ hv heig
  rw [Complex.coe_smul, ← nonneg_iff_posSemidef, sub_nonneg]
  rw [smul_smul, show (1/2 : ℝ) * (t*a - (t*t)*b) = (t*a - (t*t)*b)/2 by ring] at h₂
  have hh : energy Q = (1/2 : ℝ) • (Q*Q) := by
    rw [energy, ← Complex.coe_smul (1/2 : ℝ), Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  rwa [hh]

theorem line_lower {B : Register n} {α t : ℝ} (ha : Admissible A) (hb : Bᴴ = B)
    (h : Test α A B) (ht : 0 ≤ t) (d : ℕ) :
    (t * (2*(((d+1 : ℕ) : ℝ) - ends B)) - (t*t)*(((d+1 : ℕ) : ℝ) * rate A))/2 ≤
      lineE α (n+d+2) := by
  refine energy_lower (S := back (total A d) 1) (line_herm α)
    (by rw [back_star, total_herm ha, conjTranspose_one]) (line_bottom α _) ht ?_ ?_
  · rw [bracket_line ha]
    simpa only [back_smul, back_one] using back_mono (bracket_total ha hb h d)
  · rw [back_mul, one_mul]
    simpa only [back_smul, back_one] using back_mono (total_square_le ha d)

/-- A finite witness forces positive energy density. We use the finite-size
bound of KitaevLimit to reduce positivity to one sufficiently long chain. -/
theorem Test.positive {α : ℝ} {B : Register n} (h : Test α A B)
    (hα : α ∈ Icc 0 (1/2 : ℝ)) (ha : Admissible A) (hb : Bᴴ = B) :
    0 < densityE α := by
  have hr : 0 ≤ rate A := by unfold rate; positivity
  let t := 1 / (rate A + 1)
  have ht : 0 < t := by unfold t; positivity
  have hid : t * (rate A + 1) = 1 := one_div_mul_cancel (by positivity)
  have hl : t*t*rate A ≤ t := by nlinarith [congrArg (fun x : ℝ => t*x) hid]
  obtain ⟨d, hd⟩ := exists_nat_gt (9/t + 2*ends B)
  apply (positive_iff_witness hα).mpr
  refine ⟨n+d+2, lt_of_lt_of_le ?_ (line_lower ha hb h ht.le d)⟩
  have hlt : 9 < t * (((d+1 : ℕ) : ℝ) - 2*ends B) := by
    rw [mul_comm, ← div_lt_iff₀ ht]
    push_cast
    linarith
  linarith [mul_le_mul_of_nonneg_right hl (show (0 : ℝ) ≤ ((d+1 : ℕ) : ℝ) by positivity)]

end
end Theory.KitaevBlock
