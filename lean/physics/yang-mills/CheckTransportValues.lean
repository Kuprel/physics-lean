import CheckTransport
import CheckWardValues

/-!
# Translating the negative-time cluster of a reflected product
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonAxes WilsonTime
variable {c h α : ℝ} {u w : Raw C} {v : List C.Token}

open WilsonShell WilsonFlux
open scoped ContDiff

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

def stressAt (w : Raw C) (L : ℝ) :=
  let z := joined E.lattice w L
  signal T (marks T z) (WithLp.toLp 2 (sites z)) timeAxis

theorem transported (f : w ∈ Future C) (a : w ≠ []) {R L : ℝ}
    (h : Inside R (reflected E.lattice w)) (l : 0 < L) (p : R < L/16) :
    HasDerivAt (tracePair E.lattice T w)
      (-(balance (E.stressAt w L) (cutoff L)).re) L := by
  let z := joined E.lattice w L
  have g' : Good z := disjoint_halves E.lattice f (shift_future f l.le)
  have d : HasDerivAt (fun t : ℝ => (read T none (transfer t z)).re)
      (balance (E.stressAt w L) (cutoff L)).re 0 := by
    simp_rw [transfer_eq]
    exact E.ward_derivative (x:=WithLp.toLp 2 (sites z)) (marks T z) (good_sites.mp g')
      timeAxis (past_joined E.lattice f a L) (joined_patch E.lattice f h l p)
  have s : HasDerivAt (fun r : ℝ => L-r) (-1) L :=
    (hasDerivAt_id' L).const_sub L
  have d' : HasDerivAt (fun t : ℝ => (read T none (transfer t z)).re)
      (balance (E.stressAt w L) (cutoff L)).re (L-L) := by rwa [sub_self]
  have j := d'.scomp L s
  simp only [neg_smul,one_smul] at j
  apply j.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds l] with t ht
  exact (E.shifted_eq f l.le (le_of_lt ht)).symm

theorem stressAt_bound (p : 0 < α) (k : E.StressTail α) (f : w ∈ Future C) (a : Axis) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ L : ℝ in atTop, ∀ y, L/16 ≤ ‖y‖ → ‖y‖ ≤ L/8 →
      |(E.stressAt w L a y).re - (E.stressAt w L a (Sector.anchor L)).re| ≤
        M * Real.exp (-WilsonShell.rate α * L) := by
  obtain ⟨c,hc,j⟩ := spread_exists f.1
  obtain ⟨R,r,b,d⟩ := radius_exists (reflected E.lattice w) w
  obtain ⟨M,m,u⟩ := E.shell_bound p k a timeAxis hc r
    ((reflected E.lattice w).map Prod.snd) (w.map Prod.snd)
  refine ⟨M,m,?_⟩
  filter_upwards [u] with L h
  intro x y z
  simp only [stressAt,E.signal_read]
  exact h _ _ ⟨rfl,j.mirror E.lattice⟩ b ⟨rfl,j⟩ d x y z

theorem transport_estimate (p : 0 < α) (k : E.StressTail α) (f : w ∈ Future C) (a : w ≠ []) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
      DifferentiableAt ℝ (tracePair E.lattice T w) L ∧
      |deriv (tracePair E.lattice T w) L| ≤ B * L^3 * Real.exp (-WilsonShell.rate α * L) := by
  choose M m u using E.stressAt_bound p k f
  obtain ⟨R,_,r,_⟩ := radius_exists (reflected E.lattice w) w
  refine ⟨∑ i, cost (axis i) bump * M i,
    Finset.sum_nonneg fun i _ => mul_nonneg (cost_nonneg _ _) (m i).le,?_⟩
  filter_upwards [eventually_all.mpr u,eventually_gt_atTop (16*R),eventually_gt_atTop (0:ℝ)]
    with L h l z
  have q : R < L/16 := by linarith
  have t := E.transported f a r z q
  refine ⟨t.differentiableAt,?_⟩
  rw [t.deriv,abs_neg]
  have j := joined_patch E.lattice f r z q
  have d : Good (joined E.lattice w L) := disjoint_halves E.lattice f (shift_future f z.le)
  have s (i : Axis) : Regular (sites (joined E.lattice w L)) (E.stressAt w L i) :=
    E.signal_regular (x:=WithLp.toLp 2 (sites (joined E.lattice w L))) _
      (good_sites.mp d) timeAxis i
  refine (balance_bound z j.flat s (fun i => M i * Real.exp (-WilsonShell.rate α * L))
    (fun i => (E.stressAt w L i (Sector.anchor L)).re) h).trans_eq ?_
  rw [mul_comm _ (L^3),mul_assoc]
  simp only [Finset.sum_mul,mul_assoc]

end EuclideanData

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.transported
#print axioms WilsonPublicCheck.Reflected.EuclideanData.transport_estimate
