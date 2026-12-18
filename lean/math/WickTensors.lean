import math.WickWords
import math.FockSteps
import math.WordTensor

/-!
# Bose tensors and the contraction recurrence

Insertion in all slots gives the sum over permutations without a
factorial denominator. Its adjoint and its leading slice determine the
normalization and the sum over pairings on arbitrary Hilbert spaces.
-/
namespace Theory.Ruelle
open DiagonalEnergy ExchangeSpace FockSlices FockInsertion WordTensor
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {M I : Type*}

theorem put_sum (v u : Space M) {x : Full M} (hx : Exchange 1 x) (w : List M) :
    HasSum (fun i => conj (v i) * put 1 u (slice x i) w) (put 1 u (reduce v x) w) := by
  induction w generalizing x with
  | nil => simp [put]
  | cons j w ih =>
    rw [put, one_mul, slice_reduce _ _ hx, one_smul]
    apply (((reduce_sum v x w).mul_left (u j)).add (ih (cut_sign hx j))).congr_fun
    intro i
    have e : slice (slice x i) j = slice (slice x j) i := by
      apply lp.ext
      funext l
      simpa only [List.nil_append, one_mul, slice_eval] using hx [] i j l
    simp only [put, one_mul, e, slice_eval]
    ring

theorem reduce_insert (v u : Space M) {n : ℕ} {x : Full M} (hx : Pure n x)
    (hs : Exchange 1 x) (w : List M) :
    reduce v (insertAll 1 (by simp) u hx) w =
      ⟪v,u⟫_ℂ * x w + put 1 u (reduce v x) w := by
  apply (reduce_sum v (insertAll 1 (by simp) u hx) w).unique
  apply (((lp.hasSum_inner (𝕜 := ℂ) v u).mul_right (x w)).add (put_sum v u hs w)).congr_fun
  intro i
  rw [insert_eval, put, RCLike.inner_apply']
  ring

variable (v : I → Space M)

def raw : (l : List I) → {x : Full M // Pure l.length x}
  | [] => ⟨tensor [], length_support []⟩
  | i :: l =>
    ⟨insertAll 1 (by simp) (v i) (raw l).property, by
      intro w hw
      rw [insert_eval]
      exact pure_put _ _ (raw l).property w hw⟩

def sym (l : List I) : Full M := (raw v l).val

theorem sym_pure (l : List I) : Pure l.length (sym v l) := (raw v l).property

theorem sym_next (i : I) (l : List I) :
    sym v (i::l) = insertAll 1 (by simp) (v i) (raw v l).property := rfl

theorem exchanged (l : List I) : Exchange 1 (sym v l) := by
  induction l with
  | nil =>
    intro p a b q
    rw [sym_pure v [] (p ++ a::b::q) (by simp), sym_pure v [] (p ++ b::a::q) (by simp), mul_zero]
  | cons i l ih =>
    intro p a b q
    rw [sym_next, insert_eval, insert_eval]
    exact exchange_put (by simp) (v i) ih p a b q

theorem sym_pair (l : List I) {x : Full M} (hx : Exchange 1 x) :
    ⟪sym v l, x⟫_ℂ = (l.length.factorial : ℂ) * ⟪tensor (l.map v), x⟫_ℂ := by
  induction l generalizing x with
  | nil => simp [sym, raw]
  | cons i l ih =>
    rw [sym_next, FockAdjoint.reverse_dual _ (by simp)]
    · change _ * ⟪sym v l, reduce (v i) x⟫_ℂ = _
      rw [ih (reduce_exchange _ _ hx), reduce_right, List.map_cons, tensor, List.length_cons,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
      rfl
    · exact hx

def putAt (u : Space M) (w : List M) : Full M →ₗ[ℂ] ℂ where
  toFun x := put 1 u x w
  map_add' _ _ := FockSteps.put_add _ _ _ _
  map_smul' _ _ := put_smul _ _ _ _ _

def valueAt (w : List M) : Full M →ₗ[ℂ] ℂ where
  toFun x := x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sym_reduce (u : Space M) (l : List I) :
    reduce u (sym v l) = pick (fun j => ⟪u, v j⟫_ℂ) (sym v) l := by
  induction l with
  | nil =>
    apply lp.ext
    funext w
    change reduce u (sym v []) w = 0
    refine (reduce_sum _ _ _).unique ?_
    convert (hasSum_zero (β := M) (α := ℂ)) using 1
    funext i
    rw [sym_pure v [] (i::w) (by simp), mul_zero]
  | cons i l ih =>
    apply lp.ext
    funext w
    change reduce u (sym v (i::l)) w = valueAt w (pick (fun j => ⟪u, v j⟫_ℂ) (sym v) (i::l))
    refine (reduce_insert u (v i) (sym_pure v l) (exchanged v l) w).trans ?_
    rw [ih, pick, map_add, map_smul]
    have e := linear_pick (putAt (v i) w) (fun j => ⟪u, v j⟫_ℂ) (sym v) l
    change put 1 (v i) _ w = _ at e
    rw [e, linear_pick]
    congr 2
    funext r
    change put 1 (v i) (sym v r) w = sym v (i::r) w
    rw [sym_next, insert_eval]
    rfl

theorem paired (l r : List I) :
    ⟪tensor (l.map v), sym v r⟫_ℂ = wick v l r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp [wick, sym, raw, tensor, ket]
    | cons i l =>
      simp [wick, tensor, sym_next, ket, lp.inner_single_left, RCLike.inner_apply,
        FockAdjoint.empty]
  | cons i l ih =>
    change ⟪extend (v i) (tensor (l.map v)), sym v r⟫_ℂ = _
    rw [← reduce_right, sym_reduce]
    have h := map_pick (innerSL ℂ (tensor (l.map v))) (fun j => ⟪v i, v j⟫_ℂ) (sym v) r
    simpa only [innerSL_apply_apply, ih, wick] using h

end
end Theory.Ruelle
