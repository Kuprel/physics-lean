import math.KitaevWitness
import math.KitaevCheck

/-!
# Correctness of the finite Kitaev tests

Relate integer row indices to the bit strings in the target. Identify
the charge, the three anticommutation tests, and the two translates of
the boundary correction in the same ordering. The final test verifies
a Gram decomposition with a remainder bounded entry by entry.
-/

set_option autoImplicit false

namespace Theory.KitaevCheck
open Matrix Filter Set ManyBitPauli Kitaev
  KitaevBound KitaevLimit KitaevBlock KitaevPacking
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator
open Qubit (σx σz)
noncomputable section

variable {n k : ℕ}

/-! ## Numbering the computational basis -/

def low (x : Bits (n+1)) : Bits n := fun i => x i.castSucc
def high (x : Bits (n+1)) : Bits n := fun i => x i.succ

def idx : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | _+1, x => (x 0).val + 2 * idx (high x)

theorem idx_lt {n : ℕ} (x : Bits n) : idx x < 2^n := by
  induction n with
  | zero => simp [idx]
  | succ n ih =>
    rw [idx, pow_succ]
    have := ih (high x)
    have := (x 0).isLt
    omega

theorem idx_mod (x : Bits (n+1)) : idx x % 2 = (x 0).val := by
  rw [idx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt]

theorem idx_div (x : Bits (n+1)) : idx x / 2 = idx (high x) := by
  rw [idx, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (x 0).isLt, zero_add]

theorem idx_inj (n : ℕ) : Function.Injective (@idx n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y h
    have h₀ : x 0 = y 0 := Fin.ext (by rw [← idx_mod, ← idx_mod, h])
    have ht : high x = high y := ih (by rw [← idx_div, ← idx_div, h])
    funext i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i => exact congrFun ht i

theorem idx_back (x : Bits (n+1)) :
    idx x = idx (low x) + 2^n * (x (Fin.last n)).val := by
  induction n with
  | zero => simp [idx]
  | succ n ih =>
    conv_rhs => rw [idx]
    rw [idx, ih (high x), pow_succ]
    have he : high (low x) = low (high x) := rfl
    rw [he]
    change (x 0).val + 2 * (idx (low (high x)) + 2^n * (x (Fin.last (n+1))).val) =
      (x 0).val + 2 * idx (low (high x)) + _ * (x (Fin.last (n+1))).val
    ring

theorem idx_highest (x : Bits (n+1)) :
    idx x / 2^n = (x (Fin.last n)).val := by
  rw [idx_back, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (idx_lt _), zero_add]

theorem idx_low (x : Bits (n+1)) : idx x % 2^n = idx (low x) := by
  rw [idx_back, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (idx_lt _)]

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by simp [Bits]

def number (n : ℕ) : Bits n ≃ Fin (2^n) :=
  Equiv.ofBijective (fun x => ⟨idx x, idx_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => idx_inj n (congrArg Fin.val h), by simp⟩)

theorem number_val (x : Bits n) : (number n x).val = idx x := rfl

theorem flip_lt (x : Bits (n+1)) : flip (idx x) < 2^(n+1) := by
  have h := idx_lt (high x)
  rw [flip, idx_div, pow_succ]
  omega

def toggle (x : Bits (n+1)) : Bits (n+1) :=
  (number (n+1)).symm ⟨flip (idx x), flip_lt x⟩

theorem idx_toggle (x : Bits (n+1)) : idx (toggle x) = flip (idx x) := by
  rw [← number_val, toggle, Equiv.apply_symm_apply]

theorem entry_head (x y : Bits (n+1)) :
    head n x y = (headX (idx x) (idx y) : ℂ) := by
  have hx : σx (x 0) (y 0) = if (x 0).val = (y 0).val then 0 else 1 := by
    generalize x 0 = i
    generalize y 0 = j
    fin_cases i <;> fin_cases j <;> simp [Qubit.σx]
  rw [head, front_apply, hx, Matrix.one_apply, headX, idx_mod, idx_mod, idx_div, idx_div]
  change _ * (if high x = high y then _ else _) = _
  simp only [(idx_inj n).eq_iff]
  split_ifs <;> simp

theorem entry_toggle (x y : Bits (n+1)) :
    head n x y = if toggle x = y then 1 else 0 := by
  simp only [entry_head, ← (idx_inj (n+1)).eq_iff, idx_toggle, headX, flip]
  split_ifs <;> first | norm_num; done | omega

theorem entry_toggle' (x y : Bits (n+1)) :
    head n x y = if x = toggle y then 1 else 0 := by
  simp only [entry_head, ← (idx_inj (n+1)).eq_iff, idx_toggle, headX, flip]
  split_ifs <;> first | norm_num; done | omega

/-! ## The diagonal signs and the block charge -/

def readout (n : ℕ) (M : ℕ → ℕ → ℤ) : Register n :=
  Matrix.of fun x y => (M (idx x) (idx y) : ℂ)

theorem readout_apply (M : ℕ → ℕ → ℤ) (x y : Bits n) :
    readout n M x y = (M (idx x) (idx y) : ℂ) := rfl

theorem z_entry (x y : Bits (n+1)) :
    σz (x 0) (y 0) = if x 0 = y 0 then (sign (idx x) : ℂ) else 0 := by
  rw [sign, idx_mod]
  generalize x 0 = i
  generalize y 0 = j
  fin_cases i <;> fin_cases j <;> norm_num [Qubit.σz]

theorem phase_step {D : Register n}
    (h : D = diagonal (fun x => (phase k (idx x) : ℂ))) :
    front σz D = diagonal (fun x => (phase (k+1) (idx x) : ℂ)) := by
  ext x y
  rw [front_apply, z_entry]
  change _ * D (high x) (high y) = _
  rw [h, diagonal_apply, diagonal_apply, phase, idx_div, Int.cast_mul]
  have he : x = y ↔ x 0 = y 0 ∧ high x = high y := by
    rw [← (peel n).injective.eq_iff, Prod.mk.injEq]
    rfl
  simp only [he]
  split_ifs <;> simp_all

theorem parity_diag (n : ℕ) :
    parity n = diagonal (fun x => (phase n (idx x) : ℂ)) := by
  induction n with
  | zero => simp [parity_zero, phase, diagonal_one]
  | succ n ih => rw [parity_front]; exact phase_step ih

theorem prior_diag (n : ℕ) :
    prior n = diagonal (fun x => (phase n (idx x) : ℂ)) := by
  induction n with
  | zero => simp [prior, parity_zero, back_one, phase, diagonal_one]
  | succ n ih => rw [prior_front]; exact phase_step ih

theorem q_zero (t : ℤ) :
    readout 1 (localQ t 1) = ((100000 : ℂ) - t) • head 0 := by
  ext x y
  have hx : idx x / 2 = 0 := by rw [idx_div, idx]
  have hy : idx y / 2 = 0 := by rw [idx_div, idx]
  rw [readout_apply, localQ, Matrix.smul_apply, entry_head, localQ]
  simp only [headX, hx, hy]
  split_ifs <;> norm_num

theorem q_step (n : ℕ) (t : ℤ) :
    readout (n+2) (localQ t (n+2)) =
      ((100000 : ℂ) - t) • head (n+1) + (t : ℂ) • front 1 (head n) +
        front σz (readout (n+1) (localQ t (n+1))) := by
  ext x y
  rw [readout_apply, localQ, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, front_apply, front_apply, z_entry, entry_head, Matrix.one_apply]
  change _ = _ + (t : ℂ) * (_ * head n (high x) (high y)) +
    _ * readout (n+1) _ (high x) (high y)
  rw [readout_apply, entry_head, idx_mod, idx_mod, idx_div, idx_div]
  simp only [headX, idx_mod, idx_div, Fin.val_inj]
  split_ifs <;> push_cast <;> ring

theorem q_eq (n : ℕ) (t : ℤ) (α : ℝ) (ht : 100000 * α = t) :
    readout (n+1) (localQ t (n+1)) = (100000 : ℝ) • block n α := by
  have hm : 100000 * (1-α) = 100000 - (t : ℝ) := by linarith
  induction n with
  | zero =>
    rw [q_zero, block_zero, smul_smul, hm, ← Complex.coe_smul (100000 - (t : ℝ))]
    push_cast
    rfl
  | succ n ih =>
    rw [q_step, block_front, smul_add, smul_add, smul_smul, smul_smul, hm, ht,
      ← front_smul (100000 : ℝ), ih, ← Complex.coe_smul (100000 - (t : ℝ)), ← Complex.coe_smul (t : ℝ)]
    push_cast
    rfl

/-! ## Error bound for the integer Gram factor -/

/-- An entrywise bound controls the bottom eigenvalue. Test the eigenvalue
equation at a coordinate maximizing the magnitude of the eigenvector. -/
theorem entry_lower {H : Register n} (hh : Hᴴ = H) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ i j, ‖H i j‖ ≤ c) :
    -(((2^n : ℕ) : ℝ) * c) • (1 : Register n) ≤ H := by
  obtain ⟨e, hp, v, hv, he⟩ := has_bottom (H := H) hh
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hm : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj) (hi j (Finset.mem_univ j))
  have hmag : |e| * ‖v i‖ ≤ ((2^n : ℕ) : ℝ) * c * ‖v i‖ := by
    calc
      _ = ‖((e : ℂ) • v) i‖ := by rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ l, H i l * v l‖ := by rw [← he]; rfl
      _ ≤ ∑ l, ‖H i l * v l‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Bits n, c * ‖v i‖ := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [norm_mul]
        exact mul_le_mul (bound i l) (hi l hl) (norm_nonneg _) hc
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul, mul_assoc]
  have he' := (abs_le.mp ((mul_le_mul_iff_of_pos_right hm).mp hmag)).1
  rw [Complex.coe_smul, ← nonneg_iff_posSemidef, sub_nonneg] at hp
  exact (smul_le_smul_of_nonneg_right he' PosSemidef.one.nonneg).trans hp

/-! ## Interpolation with the same odd operator at both endpoints -/

theorem block_affine (n : ℕ) {x y α u v : ℝ}
    (hs : u+v = 1) (hα : u*x + v*y = α) :
    block n α = u • block n x + v • block n y := by
  have h' : 1-α = u*(1-x) + v*(1-y) := by linarith
  induction n with
  | zero =>
    rw [block_zero, block_zero, block_zero, h']
    module
  | succ n ih =>
    rw [block_front, block_front, block_front, ih, front_add, front_smul, front_smul,
      h', ← hα]
    module

theorem interpolate {x y α u v : ℝ} {W : Register (n+1)} {X Y : Register n}
    (hx : Test x W X) (hy : Test y W Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1) (hα : u*x + v*y = α) :
    Test α W (u • X + v • Y) := by
  unfold Test at *
  have he := add_le_add (smul_le_smul_of_nonneg_left hx hu) (smul_le_smul_of_nonneg_left hy hv)
  rw [← add_smul, hs, one_smul] at he
  apply le_of_le_of_eq he
  rw [block_affine n hs hα, bracket_add, bracket_scale, bracket_scale,
    back_add, front_add, back_smul, back_smul, front_smul, front_smul]
  module

theorem interval_positive {x y α : ℝ} {W : Register (n+1)} {X Y : Register n}
    (hw : Admissible W) (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hx : Test x W X) (hy : Test y W Y) (hxy : x < y)
    (hα : α ∈ Icc 0 (1/2 : ℝ)) (h : α ∈ Icc x y) : 0 < densityE α := by
  let u := (y-α) / (y-x)
  let v := (α-x) / (y-x)
  have hd := sub_pos.mpr hxy
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr h.2) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr h.1) hd.le
  have hs : u+v = 1 := by
    unfold u v
    rw [← add_div, div_eq_iff hd.ne']
    ring
  have he : u*x + v*y = α := by
    unfold u v
    field_simp
    ring
  exact (interpolate hx hy hu hv hs he).positive hα hw (by
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial, star_trivial,
      hX, hY])

end
end Theory.KitaevCheck
