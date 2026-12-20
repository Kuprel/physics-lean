import math.DiskVectors
import math.DiskEvolution

/-!
# Squeezed vectors in the domains of a pair of closed operators

The coefficient vectors are normalized by 2^k k!, so that the power
series converges in the unit disk. Closedness and the ladder relations
then give the actions of both unbounded operators on the entire series.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open DiskVectors Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Adjoints (A B : Submodule ℂ (H × H)) : Prop where
  closedA : IsClosed (A : Set (H × H))
  closedB : IsClosed (B : Set (H × H))
  pair : ∀ {x a y b}, (x,a) ∈ A → (y,b) ∈ B → ⟪a,y⟫_ℂ = ⟪x,b⟫_ℂ

structure Ladder (A B : Submodule ℂ (H × H)) (d : ℕ) (e : ℕ → H) : Prop
    extends Adjoints A B where
  unit : ‖e 0‖ = 1
  empty : (e 0, 0) ∈ B
  up : ∀ k : ℕ, (e k, (2 * (k+1 : ℂ)) • e (k+1)) ∈ A
  down : ∀ k : ℕ, (e (k+1), ((d:ℂ) + 2 * k) • e k) ∈ B

variable {A B : Submodule ℂ (H × H)} {e : ℕ → H} {d : ℕ}

theorem Ladder.recurrence (h : Ladder A B d e) (k : ℕ) :
    (2 + 2 * (k:ℝ)) * ‖e (k+1)‖^2 = (d + 2 * (k:ℝ)) * ‖e k‖^2 := by
  have p := h.pair (h.up k) (h.down k)
  rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, map_mul, map_add] at p
  simp only [map_ofNat, map_natCast, map_one, RCLike.ofReal_eq_complex_ofReal] at p
  rw [show (2 + 2 * (k:ℝ)) = 2 * (k+1) by ring]
  exact_mod_cast p

theorem Ladder.ratio (h : Ladder A B d e) : Ratio e := by
  refine ⟨fun k => Real.sqrt ((d + 2 * (k:ℝ)) / (2 + 2 * k)), ?_, ?_⟩
  · simpa using (tendsto_add_mul_div_add_mul_atTop_nhds (d:ℝ) 2 2
      (d := 2) (by norm_num)).sqrt
  · intro k
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, eq_div_iff (by positivity),
      mul_comm, h.recurrence]

theorem sum_in_graph {x y : H} {u w : ℕ → H} (closed : IsClosed (A : Set (H × H)))
    (hx : HasSum u x) (hy : HasSum w y) (hm : ∀ k, (u k,w k) ∈ A) : (x,y) ∈ A := by
  exact closed.mem_of_tendsto (hx.prodMk hy) (Eventually.of_forall fun s =>
    A.sum_mem (fun k _ => hm k))

variable [CompleteSpace H] {z : ℂ}

theorem Ladder.create (h : Ladder A B d e) (hz : ‖z‖ < 1) :
    (vec e z, (2:ℂ) • vec (nextCoeff e) z) ∈ A := by
  apply sum_in_graph h.closedA (h.ratio.series hz) ((h.ratio.next.series hz).const_smul (2:ℂ))
  intro k
  have p := A.smul_mem (z^k) (h.up k)
  change (z^k • e k, z^k • (2 * (k + 1 : ℂ)) • e (k+1)) ∈ A at p
  convert p using 2
  simp only [nextCoeff, smul_smul]
  module

theorem Ladder.lower (h : Ladder A B d e) (hz : ‖z‖ < 1) :
    (vec e z, ((d:ℂ)*z) • vec e z + (2*z^2) • vec (nextCoeff e) z) ∈ B := by
  have p : HasSum (fun k : ℕ => (2 * (k:ℂ) * z^(k+1)) • e k)
      ((2*z^2) • vec (nextCoeff e) z) := by
    apply (hasSum_nat_add_iff' 1).mp
    rw [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, zero_smul, sub_zero]
    apply ((h.ratio.next.series hz).const_smul (2*z^2)).congr_fun
    intro k
    simp only [nextCoeff, Nat.cast_succ, pow_succ]
    module
  have q := (hasSum_nat_add_iff' 1).mpr (h.ratio.series hz)
  rw [Finset.sum_range_one, pow_zero, one_smul] at q
  have m := sum_in_graph h.closedB q (((h.ratio.series hz).const_smul ((d:ℂ)*z)).add p)
    (fun k => by
      have a := B.smul_mem (z^(k+1)) (h.down k)
      change (z^(k+1) • e (k+1), z^(k+1) • ((d:ℂ) + 2 * k) • e k) ∈ B at a
      convert a using 2
      rw [pow_succ]
      module)
  simpa only [Prod.mk_add_mk, sub_add_cancel, add_zero] using B.add_mem m h.empty

theorem Ladder.overlap (h : Ladder A B d e) (hz : ‖z‖ < 1) : ⟪e 0,vec e z⟫_ℂ = 1 := by
  have p (k : ℕ) : ⟪e 0,e (k+1)⟫_ℂ = 0 := by
    have m := h.pair (h.up k) h.empty
    rw [inner_smul_left, inner_zero_right] at m
    have hk : (k:ℂ) + 1 ≠ 0 := by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr k.succ_ne_zero
    rw [← inner_conj_symm, (mul_eq_zero.mp m).resolve_left (by simp [hk]), map_zero]
  rw [vec, (h.ratio.series hz).summable.tsum_eq_zero_add, pow_zero, one_smul, inner_add_right,
    inner_self_eq_norm_sq_to_K, h.unit]
  have q := (innerSL ℂ (e 0)).hasSum (show Summable (fun k => z^(k+1) • e (k+1)) from
    (summable_nat_add_iff 1).mpr (h.ratio.series hz).summable).hasSum
  have f := q.tsum_eq
  simp only [innerSL_apply_apply, inner_smul_right, p, mul_zero, tsum_zero] at f
  rw [← f]
  simp

end
end Theory.Squeezing
