import FromAxioms.FockSlices

/-!
# Inserting a mode in every slot of a particle word

The raw sum has one term per position, with the appropriate exchange
sign. First prove square summability, on any fixed particle sector, by
slicing at the first letter. Normalization comes after the adjoint identity.
-/
namespace FromAxioms.FockInsertion
noncomputable section
open DiagonalEnergy ExchangeSpace FockSlices
open scoped InnerProductSpace ComplexConjugate

variable {M : Type*} {ε : ℂ} {n : ℕ}
def Pure (n : ℕ) (x : Full M) := ∀ w : List M, w.length ≠ n → x w = 0

theorem cut {x : Full M} (h : Pure (n+1) x) (i : M) : Pure n (slice x i) := by
  intro w hw
  exact h (i::w) (by simpa using hw)

theorem cut_zero {x : Full M} (h : Pure 0 x) (i : M) : slice x i = 0 := by
  apply lp.ext
  funext w
  exact h (i::w) (by simp)

theorem cut_sign {x : Full M} (h : Exchange ε x) (i : M) : Exchange ε (slice x i) := by
  intro p a b q
  exact h (i::p) a b q

theorem remove (v : Space M) {x : Full M} (h : Pure (n+1) x) : Pure n (reduce v x) := by
  intro w hw
  refine (reduce_sum v x w).unique (hasSum_zero.congr_fun fun i => ?_)
  rw [h (i::w) (by simpa using hw), mul_zero]

def put (ε : ℂ) (v : Space M) (x : Full M) : List M → ℂ
  | [] => 0
  | i::w => v i * x w + ε * put ε v (slice x i) w

theorem put_zero (ε : ℂ) (v : Space M) (w : List M) : put ε v 0 w = 0 := by
  have hz (i : M) : slice 0 i = 0 := rfl
  induction w with
  | nil => rfl
  | cons i w ih => simp [put, hz, ih]

theorem put_smul (ε c : ℂ) (v : Space M) (x : Full M) (w : List M) :
    put ε v (c • x) w = c * put ε v x w := by
  induction w generalizing x with
  | nil => simp [put]
  | cons i w ih =>
    have h : slice (c • x) i = c • slice x i := rfl
    rw [put, put, h, ih]
    simp [mul_add, mul_left_comm]

theorem pure_put (ε : ℂ) (v : Space M) {x : Full M} (hx : Pure n x) (w : List M)
    (hw : w.length ≠ n + 1) : put ε v x w = 0 := by
  induction w generalizing x n with
  | nil => rfl
  | cons i w ih =>
    rw [put, hx w (by simpa using hw), mul_zero, zero_add]
    cases n with
    | zero => rw [cut_zero hx, put_zero, mul_zero]
    | succ k => rw [ih (cut hx i) (by simpa using hw), mul_zero]

theorem exchange_put (he : ε^2 = 1) (v : Space M) {x : Full M} (hx : Exchange ε x) :
    Exchange ε (put ε v x) := by
  intro p a b q
  induction p generalizing x with
  | nil =>
    have h : slice (slice x a) b = ε • slice (slice x b) a := by
      apply lp.ext
      funext w
      exact hx [] a b w
    simp only [List.nil_append, put, h, put_smul, slice_eval]
    linear_combination -(v a * x (b::q)) * he
  | cons i p ih =>
    simp only [List.cons_append, put, ih (cut_sign hx i)]
    rw [hx p a b q]
    ring

theorem combine (ε : ℂ) (v : Space M) (x : Full M) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ i, ∃ g : Full M, (∀ w, g w = put ε v (slice x i) w) ∧ ‖g‖ ≤ C * ‖slice x i‖) :
    ∃ z : Full M, (∀ w, z w = put ε v x w) ∧ ‖z‖ ≤ ‖v‖ * ‖x‖ + ‖ε‖ * (C * ‖x‖) := by
  choose g hg hb using h
  let G : List M → ℂ := fun w => match w with
    | [] => 0
    | i::u => g i u
  have hl (i) : ‖g i‖^2 ≤ C^2 * ‖slice x i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb i) _
  have hs : Summable (fun i => ‖g i‖^2) :=
    ((slice_sum x).1.mul_left (C^2)).of_nonneg_of_le (fun _ => sq_nonneg _) hl
  have hm : Memℓp G 2 := by
    rw [square, ← inj.summable_iff (missed (by simp [G]))]
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun i => (square _).mp (g i).property, by
      simpa only [← mass] using! hs⟩
  let y : Full M := ⟨G,hm⟩
  have hy : ‖y‖ ≤ C * ‖x‖ := by
    have hu : ‖y‖^2 ≤ (C * ‖x‖)^2 := by
      rw [← slices_eq y rfl, mul_pow]
      have hh (i) : slice y i = g i := rfl
      simp_rw [hh]
      exact (hs.tsum_le_tsum hl ((slice_sum x).1.mul_left _)).trans
        (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (slice_sum x).2 (sq_nonneg _))
    exact le_of_sq_le_sq hu (mul_nonneg hc (norm_nonneg _))
  refine ⟨extend v x + ε • y, ?_, (norm_add_le _ _).trans ?_⟩
  · rintro (_ | ⟨i,w⟩)
    · change 0 + ε * 0 = (0 : ℂ)
      simp
    change v i * x w + ε * g i w = _
    rw [put, hg]
  rw [norm_front, norm_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

theorem exists_put (he : ‖ε‖ = 1) (v : Space M) {x : Full M} (hx : Pure n x) :
    ∃ z : Full M, (∀ w, z w = put ε v x w) ∧ ‖z‖ ≤ ((n : ℝ)+1) * ‖v‖ * ‖x‖ := by
  induction n generalizing x with
  | zero =>
    refine ⟨extend v x, ?_, by simp [norm_front]⟩
    rintro (_ | ⟨i,w⟩)
    · rfl
    change v i * x w = _
    rw [put, cut_zero hx, put_zero, mul_zero, add_zero]
  | succ n ih =>
    obtain ⟨z,hz,hb⟩ := combine ε v x (((n : ℝ)+1) * ‖v‖) (by positivity)
      (fun i => ih (cut hx i))
    refine ⟨z,hz,hb.trans_eq ?_⟩
    rw [he, Nat.cast_succ]
    ring

def insertAll (ε : ℂ) (he : ‖ε‖ = 1) (v : Space M) {x : Full M} (hx : Pure n x) :=
  (exists_put he v hx).choose

theorem insert_eval (he : ‖ε‖ = 1) (v : Space M) {x : Full M} (hx : Pure n x) (w) :
    insertAll ε he v hx w = put ε v x w := (exists_put he v hx).choose_spec.1 _

theorem split (he : ‖ε‖ = 1) (v : Space M) {x : Full M} (hx : Pure (n+1) x) (i) :
    slice (insertAll ε he v hx) i =
      v i • x + ε • insertAll ε he v (cut hx i) := by
  apply lp.ext
  funext w
  change insertAll ε he v hx (i::w) = v i * x w + ε * insertAll ε he v (cut hx i) w
  rw [insert_eval, insert_eval, put]

theorem first (he : ‖ε‖ = 1) (v : Space M) {x : Full M} (hx : Pure 0 x) :
    insertAll ε he v hx = extend v x := by
  apply lp.ext
  funext w
  rw [insert_eval]
  cases w with
  | nil => rfl
  | cons i w =>
    rw [put, cut_zero hx, put_zero, mul_zero, add_zero]
    rfl

end
end FromAxioms.FockInsertion
