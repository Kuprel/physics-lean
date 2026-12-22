import math.CornerGlobal

/-!
# A local obstruction to a global scalar maximum

A differentiable lowest branch across the corner has zero slope by
symmetry. Its trace cannot be positive. It is enough to test the vertical
ray within the chamber. No reflection symmetry is needed.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Filter Set Topology
open scoped ComplexConjugate

theorem size_eq_norm (L : Gradient) : size L = ‖L‖ := by
  have p : 0 ≤ size L := Real.sqrt_nonneg _
  apply le_antisymm
  · obtain ⟨w,h,e⟩ := alignment L
    have u := L.le_opNorm w
    rwa [e,h,mul_one,Real.norm_eq_abs,abs_of_nonneg p] at u
  apply L.opNorm_le_bound p
  intro z
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg p (norm_nonneg _)),Real.norm_eq_abs,
    sq_abs,components,mul_pow,size,Real.sq_sqrt (by positivity),Complex.sq_norm,Complex.normSq_apply]
  linear_combination sq_nonneg (z.re * L Complex.I - z.im * L 1)

theorem vertical {t : ℝ} (p : 0 < t) (b : t < 1) :
    chamber (point (t • (1:ℂ))) ∧ point (t • (1:ℂ)) ≠ corner := by
  have n : 1-t ≠ 0 := (sub_pos.mpr b).ne'
  have e : point (t • (1:ℂ)) = ⟨corner.re,corner.im + 2*t*corner.im/(1-t)⟩ := by
    rw [point,Complex.real_smul,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.div_ofReal]
    apply Complex.ext <;> simp
    all_goals field_simp
    ring
  have v : 0 < 2*t*corner.im/(1-t) :=
    div_pos (mul_pos (by positivity) in_chamber.1) (sub_pos.mpr b)
  rw [e]
  refine ⟨northeast in_chamber ?_ ?_ ?_,?_⟩
  · exact le_rfl
  · exact le_add_of_nonneg_right v.le
  · exact in_chamber.2.2.1
  intro y
  have k := congrArg Complex.im y
  exact (lt_add_of_pos_right corner.im v).ne' k

variable {f : ℂ → ℝ} {H : Hessian} {S : ℂ → Set ℝ}

theorem lowest_rotates (i : invariant S)
    (l : ∀ᶠ z in 𝓝 (0:ℂ), IsLeast (S (point z)) (f z)) :
    ∀ᶠ z in 𝓝 (0:ℂ), f (rotate z) = f z := by
  filter_upwards [near,l,turn.eventually l] with z h a b
  rw [orbit i h] at b
  exact b.unique a

theorem necessary_trace (i : invariant S) (b : selfDualScalarMaximum S)
    (l : ∀ᶠ z in 𝓝 (0:ℂ), IsLeast (S (point z)) (f z)) (u : Second f H) :
    H 1 1 + H Complex.I Complex.I ≤ 0 := by
  by_contra! p
  have r := lowest_rotates i l
  have v : -(0:ℝ) < quadratic H 1 := by
    rw [u.round r,norm_one,one_pow,mul_one,radial]
    linarith
  have high := u.ray_above (u.zero_gradient r) v
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,y,w,k,q⟩ := (a.and (small.and (high.and ((approach 1).eventually l)))).exists
  obtain ⟨d,d₀,h⟩ := b
  obtain ⟨ch,n⟩ := vertical y w
  have z := l.self_of_nhds
  rw [at_center] at z
  rw [zero_mul,sub_zero,z.unique d₀,q.unique (h _ ch).1] at k
  exact (not_lt_of_ge k.le) ((h _ ch).2 n)

end
end Theory.SelfDualCorner
