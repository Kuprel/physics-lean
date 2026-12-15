import FromAxioms.SpinElementary

/-!
# An elementary presentation of the spin group

Check multiplication on the right by an upper shear and the unit Weyl
element. These generate SL(2,ℂ). The two cell formulas determine an
honest homomorphism into any group satisfying the displayed relations.
-/
namespace FromAxioms.SpinBruhat

open SpinFrame SpinElementary
noncomputable section

variable {G : Type*} [Group G]

structure Relations (x y w h : ℂ → G) : Prop where
  add : ∀ a b, x (a+b) = x a * x b
  zero : x 0 = 1
  wz : ∀ t, w t = x t * y (-t⁻¹) * x t
  hw : ∀ t, h t * w 1 = w t
  one : h 1 = 1
  mul : ∀ {s t}, s ≠ 0 → t ≠ 0 → h (s*t) = h s * h t
  dil : ∀ {t}, t ≠ 0 → ∀ z, h t * x z * (h t)⁻¹ = x (t^2*z)
  swap : ∀ z, x z * w 1 = w 1 * y (-z)
  square : w 1 * w 1 = h (-1)

theorem standard : Relations X Y W H := by
  refine ⟨X_add,X_zero,fun _ => rfl,?_,?_,H_mul,H_X,?_,?_⟩
  · intro t
    have hi : W (-1) * W 1 = 1 := by
      apply mat_injective
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat_mul, W_mat (show (-1 : ℂ) ≠ 0 by simp), W_mat one_ne_zero,
          mat_one, Matrix.mul_apply, Fin.sum_univ_two]
    rw [H, mul_assoc, hi, mul_one]
  · apply mul_right_cancel (b := H 1)
    rw [← H_mul one_ne_zero one_ne_zero, one_mul, one_mul]
  · intro z
    have h := W_Y one_ne_zero (-z)
    rw [one_pow, one_mul, neg_neg, mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  · apply mat_injective
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat_mul, W_mat one_ne_zero, H_mat (show (-1 : ℂ) ≠ 0 by simp),
        Matrix.mul_apply, Fin.sum_univ_two]

variable {x y w h : ℂ → G} (r : Relations x y w h)
include r

theorem move {t : ℂ} (ht : t ≠ 0) (s z : ℂ) :
    x s * h t * x z = x (s+t^2*z) * h t := by
  rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp (r.dil ht z), r.add, mul_assoc]

theorem exchange {t u : ℂ} (ht : t ≠ 0) (hu : u ≠ 0) (s : ℂ) :
    x s * w t * x u * w 1 =
      x (s+(-t)^2*(-u⁻¹)) * w (-t * u⁻¹) * x (-u⁻¹) := by
  have hy : y (-u) = x (-u⁻¹) * w u⁻¹ * x (-u⁻¹) := by
    rw [r.wz, inv_inv, ← mul_assoc, ← mul_assoc, ← r.add, neg_add_cancel, r.zero,
      one_mul, mul_assoc, ← r.add, add_neg_cancel, r.zero, mul_one]
  have hh : w t * w 1 = h (-t) := by
    rw [← r.hw t, mul_assoc, r.square, ← r.mul ht (neg_ne_zero.mpr one_ne_zero), mul_neg_one]
  rw [mul_assoc _ (x u), r.swap, ← mul_assoc, mul_assoc (x s), hh, hy,
    ← mul_assoc, ← mul_assoc, move r (neg_ne_zero.mpr ht), mul_assoc (x _) (h _),
    ← r.hw u⁻¹, ← mul_assoc (h _), ← r.mul (neg_ne_zero.mpr ht) (inv_ne_zero hu), r.hw]

def sectionMap (x w h : ℂ → G) (g : Spinor) : G :=
  let a := mat g 0 0
  let b := mat g 0 1
  let c := mat g 1 0
  let d := mat g 1 1
  if c = 0 then x (b*a) * h a else x (a/c) * w (-c⁻¹) * x (d/c)

omit r in
theorem triangular (x w h : ℂ → G) (s t : ℂ) (ht : t ≠ 0) :
    sectionMap x w h (X s * H t) = x s * h t := by
  simp [sectionMap, small_mat s t ht, ht]

omit r in
theorem open_cell (x w h : ℂ → G) (s t u : ℂ) (ht : t ≠ 0) :
    sectionMap x w h (X s * W t * X u) = x s * w t * x u := by
  simp only [sectionMap, big_mat s t u ht]
  simp [ht, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem shear (g : Spinor) (z : ℂ) :
    sectionMap x w h (g * X z) = sectionMap x w h g * x z := by
  by_cases he : mat g 1 0 = 0
  · obtain ⟨hn,eq⟩ := small g he
    rw [eq, move standard hn, triangular _ _ _ _ _ hn, triangular _ _ _ _ _ hn, move r hn]
  · have hn := neg_ne_zero.mpr (inv_ne_zero he)
    rw [big g he, mul_assoc _ (X _) (X _), ← X_add, open_cell _ _ _ _ _ _ hn,
      open_cell _ _ _ _ _ _ hn, r.add, ← mul_assoc]

theorem reflect (g : Spinor) :
    sectionMap x w h (g * W 1) = sectionMap x w h g * w 1 := by
  by_cases he : mat g 1 0 = 0
  · obtain ⟨hn,eq⟩ := small g he
    have he' (s t : ℂ) : X s * H t * W 1 = X s * W t * X 0 := by
      rw [mul_assoc, standard.hw, X_zero, mul_one]
    rw [eq, he', open_cell _ _ _ _ _ _ hn, r.zero, mul_one, triangular _ _ _ _ _ hn,
      mul_assoc, r.hw]
  · have hn := neg_ne_zero.mpr (inv_ne_zero he)
    rw [big g he, open_cell _ _ _ _ _ _ hn]
    by_cases hz : mat g 1 1 / mat g 1 0 = 0
    · rw [hz, X_zero, r.zero, mul_one, mul_one, ← standard.hw (-(mat g 1 0)⁻¹),
        ← r.hw (-(mat g 1 0)⁻¹)]
      rw [mul_assoc (X _), mul_assoc (x _), mul_assoc (H _), mul_assoc (h _),
        standard.square, r.square, ← standard.mul hn (neg_ne_zero.mpr one_ne_zero),
        ← r.mul hn (neg_ne_zero.mpr one_ne_zero), triangular _ _ _ _ _
          (mul_ne_zero hn (neg_ne_zero.mpr one_ne_zero))]
    · rw [exchange standard hn hz, open_cell _ _ _ _ _ _
        (mul_ne_zero (neg_ne_zero.mpr hn) (inv_ne_zero hz)), exchange r hn hz]

theorem opposite (g : Spinor) (z : ℂ) :
    sectionMap x w h (g * Y z) = sectionMap x w h g * y z := by
  have he := standard.swap (-z)
  rw [neg_neg] at he
  have he' := r.swap (-z)
  rw [neg_neg] at he'
  let k := g * (W 1)⁻¹
  have hk : k * W 1 = g := inv_mul_cancel_right g (W 1)
  conv => lhs; rw [← hk, mul_assoc, ← he, ← mul_assoc, reflect r, shear r, mul_assoc, he']
  rw [← mul_assoc, ← reflect r, hk]

theorem weyl (g : Spinor) (t : ℂ) :
    sectionMap x w h (g * W t) = sectionMap x w h g * w t := by
  rw [W, ← mul_assoc, ← mul_assoc, shear r, opposite r, shear r, r.wz]
  simp only [mul_assoc]

theorem diagonal (g : Spinor) (t : ℂ) :
    sectionMap x w h (g * H t) = sectionMap x w h g * h t := by
  apply mul_right_cancel (b := w 1)
  rw [← reflect r, mul_assoc g, standard.hw, weyl r, mul_assoc, r.hw]

theorem product (a b : Spinor) :
    sectionMap x w h (a*b) = sectionMap x w h a * sectionMap x w h b := by
  by_cases he : mat b 1 0 = 0
  · obtain ⟨hn,eq⟩ := small b he
    rw [eq, triangular _ _ _ _ _ hn, ← mul_assoc, diagonal r, shear r, mul_assoc]
  · have hn := neg_ne_zero.mpr (inv_ne_zero he)
    rw [big b he, open_cell _ _ _ _ _ _ hn, ← mul_assoc, ← mul_assoc, shear r, weyl r, shear r]
    simp only [mul_assoc]

theorem identity : sectionMap x w h 1 = 1 := by
  have e := product r 1 1
  rw [one_mul] at e
  exact (mul_left_cancel (e.symm.trans (mul_one _).symm))

def build (r : Relations x y w h) : Spinor →* G where
  toFun := sectionMap x w h
  map_one' := identity r
  map_mul' := product r

omit r in
theorem ext {A B : Spinor →* G} (hx : ∀ z, A (X z) = B (X z))
    (hy : ∀ z, A (Y z) = B (Y z)) : A = B := by
  apply MonoidHom.ext
  intro g
  by_cases he : mat g 1 0 = 0
  · rw [(small g he).2]
    simp only [H, W, map_mul, hx, hy]
  · rw [big g he]
    simp only [W, map_mul, hx, hy]

theorem upper (t : ℂ) : build r (X t) = x t := by
  have hm := shear r 1 t
  rw [one_mul, identity r, one_mul] at hm
  exact hm

theorem lower (t : ℂ) : build r (Y t) = y t := by
  have hm := opposite r 1 t
  rw [one_mul, identity r, one_mul] at hm
  exact hm

set_option maxHeartbeats 900000 in
/-- A continuous homomorphism on the open cell is continuous everywhere
by right translation. This avoids a singular coordinate choice at c = 0. -/
theorem continuous_build [TopologicalSpace G] [IsTopologicalGroup G]
    (cx : Continuous x) (cy : Continuous y) :
    Continuous (build r) := by
  have ent (i j) : Continuous (fun g => mat g i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp SpinTopology.continuous_mat)
  let f := build r
  have cell : ContinuousAt f (W 1) := by
    have hn : mat (W 1) 1 0 ≠ 0 := by simp [W_mat one_ne_zero]
    have hb := (ent 1 0).continuousAt (x := W 1)
    let a := fun g => mat g 0 0 / mat g 1 0
    let c := fun g => -(mat g 1 0)⁻¹
    let d := fun g => mat g 1 1 / mat g 1 0
    have ha : ContinuousAt a (W 1) := (ent 0 0).continuousAt.div hb hn
    have hc : ContinuousAt c (W 1) := (hb.inv₀ hn).neg
    have hd : ContinuousAt d (W 1) := (ent 1 1).continuousAt.div hb hn
    have hw : ContinuousAt (fun g => w (c g)) (W 1) := by
      simp_rw [r.wz]
      have hne : c (W 1) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hn)
      exact ((cx.continuousAt.comp hc).mul
        (cy.continuousAt.comp (hc.inv₀ hne).neg)).mul (cx.continuousAt.comp hc)
    have ht : ContinuousAt (fun g => x (a g) * w (c g) * x (d g)) (W 1) :=
      ((cx.continuousAt.comp ha).mul hw).mul (cx.continuousAt.comp hd)
    apply ht.congr
    filter_upwards [hb.eventually_ne hn] with g hg
    change _ = sectionMap x w h g
    symm
    simp only [sectionMap, if_neg (show mat g 1 0 ≠ 0 from hg)]
    rfl
  rw [continuous_iff_continuousAt]
  intro g
  let b := g⁻¹ * W 1
  have he : g * b = W 1 := mul_inv_cancel_left _ _
  have hc : ContinuousAt f (g*b) := by rw [he]; exact cell
  have ht : ContinuousAt (fun z => f (z*b) * (f b)⁻¹) g :=
    (hc.comp (f := fun z => z*b) (continuousAt_id.mul_const b)).mul_const _
  simpa only [map_mul, mul_inv_cancel_right] using ht

end
end FromAxioms.SpinBruhat
