import FromAxioms.Raychaudhuri

/-!
# A finite focusing time in the three-dimensional normal space

The parameter is proper time. The Jacobi equation is required only until
the proposed deadline. A singular Jacobi matrix is the focal event.
-/
namespace FromAxioms.TimelikeFocusing
open Set Raychaudhuri
noncomputable section

theorem deadline (θ D : ℝ → ℝ) (h0 : θ 0 < 0)
    (hd : ∀ t ∈ Icc 0 (3/|θ 0|), HasDerivAt θ (D t) t)
    (hD : ∀ t ∈ Icc 0 (3/|θ 0|), D t ≤ -(θ t ^ 2)/3) : False := by
  let L := 3/|θ 0|
  have hl : 0 < L := div_pos (by norm_num) (abs_pos.mpr h0.ne)
  have ha : AntitoneOn θ (Icc 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h := interior_subset ht
      rw [(hd t h).deriv]
      exact (hD t h).trans (by nlinarith [sq_nonneg (θ t)])
  have a := left_mem_Icc.mpr hl.le
  have b := right_mem_Icc.mpr hl.le
  have hn (t) (ht : t ∈ Icc 0 L) : θ t < 0 := (ha a ht ht.1).trans_lt h0
  let f := fun t => (θ t)⁻¹ - t/3
  have df (t) (ht : t ∈ Icc 0 L) :
      HasDerivAt f (-D t / θ t ^ 2 - 1/3) t := by
    exact ((hd t ht).inv (hn t ht).ne).sub ((hasDerivAt_id' t).div_const 3)
  have hm : MonotoneOn f (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (df t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h := interior_subset ht
      rw [(df t h).deriv,sub_nonneg,le_div_iff₀ (sq_pos_of_ne_zero (hn t h).ne)]
      linarith [hD t h]
  have e : L/3 = -(θ 0)⁻¹ := by
    rw [show L = 3/|θ 0| from rfl,abs_of_neg h0]
    field_simp
  have w := hm a b hl.le
  dsimp [f] at w
  linarith [inv_lt_zero.mpr (hn L b)]

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

theorem focal_point (J J' K : ℝ → Mat) (h0 : expansion J J' 0 < 0)
    (jac : ∀ t ∈ Icc 0 (3/|expansion J J' 0|), Deviation J J' K t)
    (tw : ∀ t ∈ Icc 0 (3/|expansion J J' 0|), twist (deformation J J' t) = 0)
    (ric : ∀ t ∈ Icc 0 (3/|expansion J J' 0|), 0 ≤ (K t).trace) :
    ∃ t ∈ Icc 0 (3/|expansion J J' 0|), (J t).det = 0 := by
  by_contra! reg
  let S := fun t => shear (deformation J J' t)
  let D := fun t => -(expansion J J' t ^ 2 / 3) - (S t * S t).trace - (K t).trace
  apply deadline (expansion J J') D h0
  · intro t ht
    simpa [D,S,tw t ht] using
      raychaudhuri_usual_form J J' K t (jac t ht) (reg t ht) (by decide)
  · intro t ht
    have h : 0 ≤ (S t * S t).trace := trace_sq_symm_nonneg _ (shear_isSymm _)
    dsimp only [D]
    linarith [ric t ht]

end
end FromAxioms.TimelikeFocusing
