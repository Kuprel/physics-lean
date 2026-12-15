import FromAxioms.WordEvolution

/-!
# Exchange symmetry and particle number under time evolution

The proof swaps two adjacent factors against a general square-summable
state. Slicing the inner product avoids any change of order of a
conditionally convergent sum.
-/

namespace FromAxioms.ExchangeMotion
noncomputable section
open DiagonalEnergy ExchangeSpace FockSlices WordTensor WordEvolution Stone
open scoped InnerProductSpace

variable {M : Type*} {ε : ℂ} {x : Full M}

theorem swap (hx : Exchange ε x) (u v : Space M) (y : Full M) :
    ⟪extend u (extend v y), x⟫_ℂ = ε * ⟪extend v (extend u y), x⟫_ℂ := by
  rw [← reduce_right]
  refine (slice_inner _ _ (.inl rfl)).unique
    (((slice_inner (extend v (extend u y)) x (.inl rfl)).mul_left ε).congr_fun fun i => ?_)
  rw [front_slice, front_slice, slice_reduce u x hx, inner_smul_left, inner_smul_left,
    inner_smul_right, reduce_right, mul_left_comm]

theorem swap_tensor (hx : Exchange ε x) (p : List (Space M)) (u v : Space M) (q) :
    ⟪tensor (p ++ u::v::q), x⟫_ℂ = ε * ⟪tensor (p ++ v::u::q), x⟫_ℂ := by
  induction p generalizing x with
  | nil =>
    simp only [List.nil_append, tensor]
    exact swap hx u v (tensor q)
  | cons a p ih =>
    rw [List.cons_append, List.cons_append, tensor, tensor]
    exact (reduce_right a _ x).symm.trans
      ((ih (reduce_exchange a x hx)).trans (congrArg (ε * ·) (reduce_right a _ x)))

theorem matrix_element [DecidableEq M] (F : Flow (Space M)) (t : ℝ) (x : Full M)
    (w : List M) :
    (flow F).U t x w = ⟪tensor (w.map fun i => F.U (-t) (ket i 1)), x⟫_ℂ := by
  have e := move (flow F) (ket w 1) x t
  rw [← coordinates, action, List.map_map, coordinates] at e
  simpa only [Function.comp_def, ket, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using e

theorem exchange (F : Flow (Space M)) (t : ℝ) (hx : Exchange ε x) :
    Exchange ε ((flow F).U t x) := by
  classical
  intro p a b q
  rw [matrix_element, matrix_element, List.map_append, List.map_append]
  simp only [List.map_cons]
  exact swap_tensor hx _ _ _ _

theorem number (F : Flow (Space M)) (t : ℝ) {n : ℕ}
    (hx : ∀ w : List M, w.length ≠ n → x w = 0) :
    ∀ w : List M, w.length ≠ n → (flow F).U t x w = 0 := by
  classical
  intro w hw
  rw [matrix_element, lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro z
  by_cases h : z.length = n
  · rw [length_support _ z (by rw [List.length_map, h]; exact Ne.symm hw), inner_zero_left]
  rw [hx z h, inner_zero_right]

end
end FromAxioms.ExchangeMotion
