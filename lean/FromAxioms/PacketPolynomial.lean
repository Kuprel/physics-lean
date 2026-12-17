import FromAxioms.PacketCode

/-!
# Polynomial shares for outgoing packets

The secret is the value at zero. The other coefficients are uniform.
On at most m nonzero nodes, adding a Lagrange interpolant to the random
part translates the readings by any prescribed vector. More than m
nodes determine the entire polynomial.
-/

namespace FromAxioms.PacketPolynomial
open PacketCode Polynomial
noncomputable section

variable {F : Type} [Field F] {n m : ℕ} (x : Fin n ↪ F)

abbrev Mask (F : Type) (m : ℕ) := Fin m → F

def noise (u : Mask F m) := (degreeLTEquiv F m).symm u

def share (a : F) (u : Mask F m) (i : Fin n) :=
  a + x i * (noise u).val.eval (x i)

private theorem low (a : F) (u : Mask F m) :
    (C a + X * (noise u).val).degree < ↑(m + 1 : ℕ) := by
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos m)
  · rw [degree_mul, degree_X, add_comm (1 : WithBot ℕ), Nat.cast_add, Nat.cast_one]
    exact WithBot.add_lt_add_right (by simp) (mem_degreeLT.mp (noise u).property)

/-- Any more than m visible evaluations determine the secret and the mask. -/
theorem recover (s : Finset (Fin n)) (hs : m < n - s.card)
    (a b : F) (u v : Mask F m) (h : ∀ i, i ∉ s → share x a u i = share x b v i) :
    a = b ∧ u = v := by
  have hcard : (m + 1 : ℕ) ≤ sᶜ.card := by simpa [Finset.card_compl] using hs
  have he := eq_of_degrees_lt_of_eval_index_eq sᶜ x.injective.injOn
    ((low a u).trans_le (Nat.cast_le.mpr hcard)) ((low b v).trans_le (Nat.cast_le.mpr hcard))
    (by
      intro i hi
      simpa [share] using h i (Finset.mem_compl.mp hi))
  have hab : a = b := by simpa using congrArg (eval 0) he
  subst b
  have hv : (noise u).val = (noise v).val := mul_left_cancel₀ X_ne_zero (add_left_cancel he)
  exact ⟨rfl, (degreeLTEquiv F m).symm.injective (Subtype.ext hv)⟩

variable (hx : ∀ i, x i ≠ 0)
include hx

theorem shifts (s : Finset (Fin n)) (hs : s.card ≤ m) (y : View s F) :
    ∃ z : Mask F m, ∀ a (u : Mask F m) (i : ↥s),
      share x a (u + z) i = share x a u i + y i := by
  let r := fun i => if hi : i ∈ s then y ⟨i,hi⟩ / x i else 0
  let f : degreeLT F m :=
    ⟨Lagrange.interpolate s x r, mem_degreeLT.mpr
      ((Lagrange.degree_interpolate_lt r x.injective.injOn).trans_le (Nat.cast_le.mpr hs))⟩
  refine ⟨degreeLTEquiv F m f, fun a u i => ?_⟩
  have he : f.val.eval (x i) = y i / x i := by
    change eval (x i) (Lagrange.interpolate s x r) = _
    rw [Lagrange.eval_interpolate_at_node r x.injective.injOn i.property]
    exact dif_pos i.property
  have hn : noise (u + degreeLTEquiv F m f) = noise u + f := by simp [noise]
  rw [share, share, hn, Submodule.coe_add, eval_add, he, mul_add, mul_div_cancel₀ _ (hx i),
    add_assoc]

variable [Fintype F] [DecidableEq F]

/-- Averaging over the mask gives the uniform product measure on the chosen nodes. -/
theorem uniform (s : Finset (Fin n)) (hs : s.card ≤ m) (a : F) (y : View s F) :
    (∑ u : Mask F m, if (fun i : ↥s => share x a u i) = y then
      (Fintype.card (Mask F m) : ℝ)⁻¹ else 0) = (Fintype.card (View s F) : ℝ)⁻¹ := by
  let f (v : View s F) := ∑ u : Mask F m, if (fun i : ↥s => share x a u i) = v then
      (Fintype.card (Mask F m) : ℝ)⁻¹ else 0
  have hf (v : View s F) : f y = f v := by
    obtain ⟨z,hz⟩ := shifts x hx s hs (v-y)
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun u => ?_
    have eq : (fun i : ↥s => share x a (u+z) i) = (fun i : ↥s => share x a u i) + (v-y) :=
      funext (hz a u)
    have he (w : View s F) : w + (v-y) = v ↔ w = y := by
      rw [← eq_sub_iff_add_eq, sub_sub_cancel]
    simp only [Equiv.coe_addRight, eq, he]
  have total : (Fintype.card (View s F) : ℝ) * f y = 1 := by
    calc
      _ = ∑ v : View s F, f y := by simp
      _ = ∑ v : View s F, f v := Finset.sum_congr rfl fun v _ => hf v
      _ = 1 := by
        unfold f
        rw [Finset.sum_comm]
        simp [Fintype.card_ne_zero]
  exact eq_inv_of_mul_eq_one_right total

end
end FromAxioms.PacketPolynomial
