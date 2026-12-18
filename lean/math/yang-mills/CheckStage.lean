import CheckTransferCost

/-!
# A uniform alternative for the conditional mean of the native insertion

At every sufficiently fine but fixed layer, either changing the
exterior has exponentially small effect or a pair of connected
exclusions has exponentially large amplification. The alternative
is simultaneous in the finer cutoff, period and test configurations.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

variable {d N p n : ℕ} {C : YM.Family G} (h : C.Makes)
open Real
variable {m : ℕ}

def layerRate (C : YM.Family G) := margin C.path / 2

theorem layerRate_pos (C : YM.Family G) : 0 < layerRate C := half_pos (margin_pos _)

def stagePrice (v : C.label d) (L : ℂ →L[ℝ] ℝ) (m : ℕ) :=
  ‖L‖ * ((2 + stageAllowance C m) * stageCap v m) / (C.S.a m)^d

def amplified (v : C.label d) (N : ℕ) (U V : Config G (C.side m p)) (n : ℕ) :=
  let R := C.path.rep N p m
  ∃ Y T k, growth (stageEntry v N p m) R U V Y T k ∧
    leaves 0 R.p n Y T ∧ n ≤ k ∧ exp (layerRate C * k) < amplification R U V Y T

theorem stagePrice_pos (v : C.label d) (L : ℂ →L[ℝ] ℝ) (m : ℕ) : 0 ≤ stagePrice v L m := by
  have z := stageCap_pos v m
  have t := C.S.a_pos m
  unfold stagePrice stageAllowance
  positivity

theorem layer_exponent (C : YM.Family G) (m n : ℕ) :
    exp (-(C.path.levels.budget m).supportExponent*n) ≤ exp (-layerRate C*n) := by
  rw [exp_le_exp]
  have u := (C.path.levels.budget 0).exponent_pos
  have v : (C.path.levels.budget 0).supportExponent ≤
      (C.path.levels.budget m).supportExponent := C.path.levels.fits.deepExp (Nat.zero_le m)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold layerRate margin
  linarith

theorem stage_value_bound (v : C.label d) (L : ℂ →L[ℝ] ℝ)
    (a : C.ref d ≤ m) (b : m ≤ N) {U V : Config G (C.side m p)}
    (z : stagePrice v L m * exp (-layerRate C*n) <
      |stageMean h v L b p U - stageMean h v L b p V|) :
    2 * exp (-(C.path.levels.budget m).supportExponent*n) * stageCap v m +
        stageAllowance C m * stageCap v m * exp (-layerRate C*n) <
      ‖stageValue v N p m U - stageValue v N p m V‖ := by
  have r := pow_pos (C.S.a_pos m) d
  rw [stagePrice,div_mul_eq_mul_div,div_lt_iff₀ r,mul_comm _ ((C.S.a m)^d)] at z
  have q := z.trans_le (stage_variation h v L a b U V)
  by_contra! w
  have i := mul_le_mul_of_nonneg_right (layer_exponent C m n) (stageCap_pos v m)
  have t : ‖stageValue v N p m U - stageValue v N p m V‖ ≤
      (2 + stageAllowance C m) * stageCap v m * exp (-layerRate C*n) := by
    linarith only [i,w]
  exact (not_le_of_gt q) ((mul_le_mul_of_nonneg_left t (norm_nonneg L)).trans_eq (by ring))

theorem stage_crossing (v : C.label d) (L : ℂ →L[ℝ] ℝ) (a : C.ref d ≤ m) (b : m ≤ N)
    (r : margin C.path ≤ (C.path.levels.budget m).supportExponent - overlapCost C.path m)
    {U V : Config G (C.side m p)} (j : reach C d ≤ n)
    (e : Agrees (around 0 (C.path.levels.budget m).B n) U V)
    (z : stagePrice v L m * exp (-layerRate C*n) <
      |stageMean h v L b p U - stageMean h v L b p V|) :
    amplified (m := m) (p := p) v N U V n := by
  let R := C.path.rep N p m
  let w := C.path.levels.clock.forcedAllowance m
  have k : 0 ≤ w := (exp_pos _).le
  have g := h.wilson.represents N p m b
  have c := g.good.labels
  have s := (h.calibrated d N p (a.trans b)).format m a b ((C.factory d N p).terminal.symm v)
  have t (W) : 0 < R.eval W := weight_pos h.wilson N p m b W
  have l := agrees_mono e (section_subset h a p _ j)
  have i : R.p = C.path.levels.budget m := g.vac
  have y : Agrees (around 0 R.p.B n) U V := by rw [i]; exact e
  have q := stage_value_bound h v L a b z
  rw [← i] at q
  obtain ⟨Y,T,k',u,v',g',a'⟩ := insertion_crossing (C.localSection d) (t U) (t V)
    c.boundK k (half_allowance C.path m) c.forced s (stage_bound h v a b p)
    l y (exp_pos (-layerRate C*n)).le q
  refine ⟨Y,T,k',u,v',g',lt_of_le_of_lt ?_ a'⟩
  have f : 2 * layerRate C ≤ surplus R.p w := by
    rw [i,layerRate,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact r
  have o := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ k' by exact_mod_cast g') (layerRate_pos C).le
  rw [← exp_add,exp_le_exp]
  linarith only [o,mul_le_mul_of_nonneg_right f (Nat.cast_nonneg k' : (0:ℝ) ≤ k')]

theorem stage_alternative (s : G.Simple) (v : C.label d) (L : ℂ →L[ℝ] ℝ) :
    ∀ᶠ m in atTop, ∀ N p, ∀ b : m ≤ N, ∀ (U V : Config G (C.side m p)) (n : ℕ),
      reach C d ≤ n → Agrees (around 0 (C.path.levels.budget m).B n) U V →
      |stageMean h v L b p U - stageMean h v L b p V| ≤
        stagePrice v L m * exp (-layerRate C*n) ∨
      amplified (m := m) (p := p) v N U V n := by
  filter_upwards [retain_margin C.path s,eventually_ge_atTop (C.ref d)] with m r a
  intro N p b U V n j e
  exact le_or_gt _ _ |>.imp_right (stage_crossing h v L a b r j e)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.layerRate_pos
#print axioms WilsonPublicCheck.Blocking.stagePrice_pos
#print axioms WilsonPublicCheck.Blocking.stage_crossing
#print axioms WilsonPublicCheck.Blocking.stage_alternative
