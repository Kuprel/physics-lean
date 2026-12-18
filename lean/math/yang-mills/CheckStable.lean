import CheckOmissions

/-!
# Exponential locality on a single-field stability set

The set used for each field is defined entirely by the vacuum
coefficients, with no dependence on the source, cutoff observable
or its transfer scheme. Its complement remains to be estimated.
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

def omissionRate (C : YM.Family G) := layerRate C / 4

theorem omission_pos (C : YM.Family G) : 0 < omissionRate C :=
  div_pos (layerRate_pos C) (by norm_num)

def stableField (C : YM.Family G) (N m p n : ℕ) (U : Config G (C.side m p)) :=
  StableAt 0 (C.path.rep N p m) U (omissionRate C) n

theorem absorb_overlap (C : YM.Family G) {k : ℕ}
    (r : overlapCost C.path m ≤ omissionRate C / 2)
    (q : 1 ≤ omissionRate C * n) (l : n ≤ k) :
    2 * exp (2 * ((omissionRate C + overlapCost C.path m) * k)) ≤ exp (layerRate C*k) := by
  apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by
    linarith only [add_one_le_exp 1]) (exp_pos _).le)
  have e : 1 ≤ omissionRate C * k :=
    q.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (omission_pos C).le)
  have t := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  rw [← exp_add,exp_le_exp]
  unfold omissionRate at *
  linarith only [t,e]

include h in
theorem stable_no_gain (v : C.label d) (a : C.ref d ≤ m) (b : m ≤ N)
    (j : margin C.path ≤ (C.path.levels.budget m).supportExponent - overlapCost C.path m)
    (r : overlapCost C.path m ≤ omissionRate C / 2)
    (q : 1 ≤ omissionRate C * n)
    {U V : Config G (C.side m p)} (u : stableField C N m p n U) (y : stableField C N m p n V) :
    ¬amplified (m := m) (p := p) v N U V n := by
  rintro ⟨Y,T,k,w,_,e,g⟩
  let R := C.path.rep N p m
  let t := C.path.levels.clock.forcedAllowance m
  have x := h.wilson.represents N p m b
  have f := x.good.labels
  have z : omissionRate C ≤ surplus R.p t := by
    rw [show R.p = _ from x.vac]
    change _ ≤ (C.path.levels.budget m).supportExponent - overlapCost C.path m
    have := margin_pos C.path
    unfold omissionRate layerRate
    linarith
  have s := (h.calibrated d N p (a.trans b)).format m a b ((C.factory d N p).terminal.symm v)
  have l := stable_amplification f.boundK f.forced (by exact (exp_pos _).le)
    (half_allowance C.path m) (omission_pos C).le z
    (weight_pos h.wilson N p m b U) (weight_pos h.wilson N p m b V) u y s w e
  rw [x.vac] at l
  exact not_le_of_gt g (l.trans (absorb_overlap C r q e))

/-- The same threshold on the depth works for all linear readouts and
coefficients in this degree. The neighborhood grows only linearly
with the exponent index, even in the presence of exterior flags. -/
theorem stable_locality (s : G.Simple) (d : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ∀ N p, ∀ b : m ≤ N, ∀ U V : Config G (C.side m p),
      stableField C N m p n U → stableField C N m p n V →
      Agrees (around 0 (C.path.levels.budget m).B n) U V →
      ∀ (v : C.label d) (L : ℂ →L[ℝ] ℝ),
      |stageMean h v L b p U - stageMean h v L b p V| ≤
        stagePrice v L m * exp (-layerRate C*n) := by
  filter_upwards [retain_margin C.path s,
    (cost_limit C.path s).eventually (gt_mem_nhds (half_pos (omission_pos C))),
    eventually_ge_atTop (C.ref d)] with m j r a
  have y := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (omission_pos C)
  filter_upwards [y.eventually (eventually_ge_atTop 1),eventually_ge_atTop (reach C d)] with n q t
  intro N p b U V u w e v L
  exact le_of_not_gt fun z =>
    stable_no_gain h v a b j r.le q u w (stage_crossing h v L a b j t e z)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.omission_pos
#print axioms WilsonPublicCheck.Blocking.stable_no_gain
#print axioms WilsonPublicCheck.Blocking.stable_locality
