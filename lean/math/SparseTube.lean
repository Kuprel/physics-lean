import Mathlib
import math.Irreducible

/-!
# Ordered imaginary times and a thin grid

Start from integer heights 0, 1, ..., n−1. At each height the only
measurements will use a prescribed sequence of nonzero offsets tending
to zero. Distinct slots can use different members of the sequence.
-/
namespace Theory.SparseTube
noncomputable section
set_option autoImplicit false
open Set Complex Filter Topology

abbrev Times (n : ℕ) := Fin n → ℂ

def tube (n : ℕ) : Set (Times n) := {z | StrictMono fun i => (z i).im}

def band : Set ℂ := {z | |z.re| < 1/3}

def box (n : ℕ) : Set (Times n) :=
  {z | ∀ i : Fin n, |(z i).im - (i.val:ℝ)| < 1/3}

def anchor {n : ℕ} : Times n := fun i => (i.val : ℂ) * I

def grid {n : ℕ} (r : Fin n → ℝ) : Times n := fun i => ((i.val:ℂ) + (r i : ℂ)) * I

theorem open_band : IsOpen band :=
  isOpen_lt continuous_re.abs continuous_const

theorem convex_band : Convex ℝ band := by
  intro x hx y hy a b ha hb e
  change |x.re| < 1/3 at hx
  change |y.re| < 1/3 at hy
  change |(a • x + b • y).re| < 1/3
  rw [add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
  have k : 0 < a ∨ 0 < b := by by_contra! h; linarith
  rw [abs_lt] at *
  rcases k with k|k <;> constructor <;> nlinarith

variable {n : ℕ}

theorem open_tube : IsOpen (tube n) := by
  have a : tube n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {z | (z i).im < (z j).im} := by
    ext z
    simp only [mem_iInter,mem_ofPred_eq,tube,StrictMono]
  rw [a]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (continuous_im.comp (continuous_apply i)) (continuous_im.comp (continuous_apply j))

theorem open_box : IsOpen (box n) := by
  have a : box n = ⋂ i : Fin n, {z | |(z i).im - (i.val:ℝ)| < 1/3} := by
    ext z
    simp only [mem_iInter,mem_ofPred_eq,box]
  rw [a]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (((continuous_im.comp (continuous_apply i)).sub continuous_const).abs)
      continuous_const

theorem inside : box n ⊆ tube n := by
  intro z h i j l
  have p : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from l)
  linarith [(abs_lt.mp (h i)).2,(abs_lt.mp (h j)).1]

theorem center : anchor ∈ box n := by
  intro i
  simp [anchor]

theorem grid_in {r : Fin n → ℝ} (h : ∀ i, |r i| < 1/3) : grid r ∈ box n := by
  intro i
  simpa [grid] using h i

def line (z : Times n) (u : ℂ) : Times n := fun i => anchor i + u * (z i - anchor i)

theorem holomorphic_line (z : Times n) : Differentiable ℂ (line z) :=
  differentiable_pi.mpr fun _ => by unfold line; fun_prop

theorem segment {z : Times n} (a : z ∈ tube n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    line z (r:ℂ) ∈ tube n := by
  intro i j p
  have h := a p
  have u : ((i.val:ℝ) < j.val) := by exact_mod_cast p
  simp only [line,anchor,add_im,mul_I_im,natCast_re,im_ofReal_mul,sub_im]
  rcases hr with ⟨q,k⟩
  rcases q.eq_or_lt with rfl|v
  · simpa
  nlinarith [mul_pos v (sub_pos.mpr h),
    mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr u.le)]

end
end Theory.SparseTube
