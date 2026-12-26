import math.UpperExtension

/-!
# The finite-rank disk profile determines the rank

After scaling, all the plane profiles have area π. Their distances
from the sharp disk strictly decrease with the rank. Equality of the
profiles at positive heights already suffices by boundary recovery.
-/
namespace Theory
noncomputable section
set_option autoImplicit false
open Filter Topology Real MeasureTheory

namespace FermiEdge

theorem deficit_succ_lt {n : ℕ} (hn : n ≠ 0) : deficit (n+1) < deficit n := by
  have h : (0:ℝ) < n := by positivity
  have e : ((n:ℝ)+1)^n < exp 1 * (n:ℝ)^n := by
    have a := pow_lt_pow_left₀ (Real.add_one_lt_exp (by positivity : (n:ℝ)⁻¹ ≠ 0))
      (by positivity) hn
    rw [← Real.exp_natCast_mul, mul_inv_cancel₀ h.ne', show (n:ℝ)⁻¹ + 1 = (n+1)/n by field_simp; ring,
      div_pow, div_lt_iff₀ (by positivity)] at a
    exact a
  rw [deficit_eq, deficit_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_pow, div_pow, pow_succ, pow_succ]
  field_simp
  exact e

theorem deficit_strict : StrictAnti (fun n => deficit (n+1)) :=
  strictAnti_nat_of_succ_lt fun n => deficit_succ_lt (Nat.succ_ne_zero n)

end FermiEdge

namespace Droplet
open FermiEdge

theorem upper_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g)
    {C D : ℝ} (a : ∀ z, ‖f z‖ ≤ C) (b : ∀ z, ‖g z‖ ≤ D)
    (e : upper f = upper g) : f = g := by
  funext x
  have q : extend f x =ᶠ[𝓝[>] (0:ℝ)] extend g x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h := congrFun e (x,log y)
    simpa only [upper, Real.exp_log (show 0 < y from hy)] using h
  exact tendsto_nhds_unique ((boundary hf a x).congr' q) (boundary hg b x)

theorem scaled_bound (n : ℕ) (z : ℂ) : ‖scaled n z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (scaled_mem n z).1]
  exact (scaled_mem n z).2

theorem profile_rank {n m : ℕ} [NeZero n] [NeZero m]
    (e : upper (scaled n) = upper (scaled m)) : n = m := by
  have h := upper_injective (scaled_cont n) (scaled_cont m) (scaled_bound n) (scaled_bound m) e
  have r := l1_error (NeZero.ne n)
  rw [h, l1_error (NeZero.ne m)] at r
  have a := mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact congrArg Nat.succ (deficit_strict.injective a.symm)

end Droplet
end
end Theory
