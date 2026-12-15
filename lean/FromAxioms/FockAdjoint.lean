import FromAxioms.FockInsertion

/-!
# The adjoint identity and the exchange contribution to the norm

Peel off the first letter. One term contracts the added particle and
each other term contracts an existing particle. Exchange gives the sign
in the second term, with no restriction to finite sets of modes.
-/
namespace FromAxioms.FockAdjoint
noncomputable section
open DiagonalEnergy ExchangeSpace FockSlices FockInsertion
open scoped InnerProductSpace ComplexConjugate

variable {M : Type*} {ε : ℂ} {n : ℕ} {x y : Full M}
  (he : ‖ε‖ = 1) (hr : conj ε = ε) (v : Space M)

theorem empty (hx : Pure n x) : insertAll ε he v hx [] = 0 :=
  (insert_eval he v hx []).trans rfl

include hr in
theorem dual (hx : Pure n x) (hy : Exchange ε y) :
    ⟪y, insertAll ε he v hx⟫_ℂ = ((n : ℂ)+1) * ⟪reduce v y, x⟫_ℂ := by
  induction n generalizing x y with
  | zero => rw [first, reduce_left]; simp
  | succ n ih =>
    have h₀ := slice_inner y (extend v x) (.inr rfl)
    rw [← reduce_left] at h₀
    have hx0 : x [] = 0 := hx [] (by simp)
    have h₁ := (slice_inner (reduce v y) x (.inr hx0)).mul_left ((n : ℂ)+1)
    have h := slice_inner y (insertAll ε he v hx) (.inr (empty he v hx))
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _) ⟪reduce v y,x⟫_ℂ]
    refine h.unique ((h₀.add h₁).congr_fun fun i => ?_)
    rw [split, front_slice, inner_add_right, inner_smul_right, inner_smul_right, ih (cut hx i) (cut_sign hy i),
      slice_reduce v y hy, inner_smul_left, hr]
    ring

include hr in
theorem reverse_dual (hx : Pure n x) (hy : Exchange ε y) :
    ⟪insertAll ε he v hx, y⟫_ℂ = ((n : ℂ)+1) * ⟪x, reduce v y⟫_ℂ := by
  simpa only [map_mul, map_add, map_one, map_natCast, inner_conj_symm] using
    congrArg conj (dual he hr v hx hy)

include hr in
theorem overlap (hx : Pure n x) (hs : Exchange ε x) :
    ⟪extend v x, insertAll ε he v hx⟫_ℂ =
      ⟪extend v x, extend v x⟫_ℂ + ε * n * ⟪reduce v x, reduce v x⟫_ℂ := by
  cases n with
  | zero => simp [first]
  | succ k =>
    have h₀ := slice_inner (extend v x) (extend v x) (.inl rfl)
    have h₁ := (slice_inner (extend v (reduce v x)) x (.inl rfl)).mul_left (ε * (↑(k+1) : ℂ))
    rw [← reduce_right] at h₁
    have h := slice_inner (extend v x) (insertAll ε he v hx) (.inl rfl)
    refine h.unique ((h₀.add h₁).congr_fun fun i => ?_)
    rw [split, front_slice, front_slice, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_left, dual he hr v (cut hx i) hs,
      Nat.cast_succ]
    ring

include hr in
theorem norm_identity (hx : Pure n x) (hs : Exchange ε x) (hε : ε^2 = 1) :
    (‖insertAll ε he v hx‖ : ℂ)^2 = ((n : ℂ)+1) *
      (((‖v‖ : ℂ) * ‖x‖)^2 + ε * n * (‖reduce v x‖ : ℂ)^2) := by
  have hs' : Exchange ε (insertAll ε he v hx) := by
    have hh : ⇑(insertAll ε he v hx) = put ε v x := funext (insert_eval he v hx)
    rw [hh]
    exact exchange_put hε v hs
  have h := reverse_dual he hr v hx hs'
  rw [reduce_right, overlap he hr v hx hs, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_front] at h
  simpa using h

end
end FromAxioms.FockAdjoint
