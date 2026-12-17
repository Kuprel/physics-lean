import FromAxioms.TimeDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration of a divergence in the time variables

Each term is differentiated in only one coordinate. This permits
arbitrary continuous dependence in the other coordinates. The domain
can have dimension zero.
-/
namespace FromAxioms.TimeFlux
open Function MeasureTheory Filter Topology
open TimeDecay (Rapid)
open SectionDecay (Times)
noncomputable section
variable {k n : ℕ}

structure Current (k : ℕ) where
  J : Fin k → Times k → ℂ
  d : Fin k → Times k → ℂ
  decay : ∀ i, Rapid (J i)
  bound : ∀ i, Rapid (d i)
  slope : ∀ i t, HasDerivAt (fun x => J i (update t i x)) (d i t) (t i)

theorem fubini (i : Fin (n+1)) {f : Times (n+1) → ℂ} (h : Integrable f volume) :
    ∫ t, f t = ∫ u : Times n, ∫ x : ℝ, f (i.insertNth x u) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have a : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have b : Integrable (fun p => f (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact a.integrable_comp_of_integrable h
  rw [← a.integral_comp' f,Measure.volume_eq_prod]
  exact integral_prod_symm _ b

namespace Current
variable (c : Current k)

def total (t : Times k) := ∑ i, c.d i t

theorem integrable : Integrable c.total volume :=
  integrable_finsetSum _ fun i _ => (c.bound i).integrable

def sub (u : Current k) : Current k where
  J i t := c.J i t - u.J i t
  d i t := c.d i t - u.d i t
  decay i := (c.decay i).sub (u.decay i)
  bound i := (c.bound i).sub (u.bound i)
  slope i t := (c.slope i t).sub (u.slope i t)

theorem total_sub (u : Current k) (t : Times k) :
    (c.sub u).total t = c.total t - u.total t := by simp only [total,sub,Finset.sum_sub_distrib]

theorem update_perm (e : Equiv.Perm (Fin k)) (i : Fin k) (t : Times k) (x : ℝ) :
    update t i x ∘ e = update (t ∘ e) (e.symm i) x := by
  funext j
  by_cases h : j = e.symm i
  · subst j; simp
  rw [comp_apply,update_of_ne (mt e.eq_symm_apply.mpr h),update_of_ne h,comp_apply]

def relabel (e : Equiv.Perm (Fin k)) : Current k where
  J i t := c.J (e.symm i) (t ∘ e)
  d i t := c.d (e.symm i) (t ∘ e)
  decay i := (c.decay _).relabel _
  bound i := (c.bound _).relabel _
  slope i t := by
    simpa only [update_perm,comp_apply,e.apply_symm_apply] using
      c.slope (e.symm i) (t ∘ e)

theorem total_relabel (e : Equiv.Perm (Fin k)) (t : Times k) :
    (c.relabel e).total t = c.total (t ∘ e) :=
  e.symm.sum_comp (fun i => c.d i (t ∘ e))

variable (l : Current (n+1)) (i : Fin (n+1)) (u : Times n)

theorem line (x : ℝ) :
    HasDerivAt (fun y => l.J i (i.insertNth y u)) (l.d i (i.insertNth x u)) x := by
  simpa only [Fin.insertNth_apply_same,Fin.update_insertNth] using l.slope i (i.insertNth x u)

theorem integral_line : ∫ x, l.d i (i.insertNth x u) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (l.line i u)
    ((l.bound i).slice i u) ((l.decay i).slice i u)

theorem left (b : ℝ) :
    ∫ x in Set.Iio b, l.d i (i.insertNth x u) = l.J i (i.insertNth b u) := by
  have h := (l.bound i).slice i u
  have a := (l.decay i).slice i u
  rw [← integral_Iic_eq_integral_Iio]
  have p := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := b)
    (fun x _ => l.line i u x) h.integrableOn a.integrableOn
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => l.line i u x) h.integrableOn p,sub_zero]

theorem right (b : ℝ) :
    ∫ x in Set.Ioi b, l.d i (i.insertNth x u) = - l.J i (i.insertNth b u) := by
  have h := (l.bound i).slice i u
  have a := (l.decay i).slice i u
  have p := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := b)
    (fun x _ => l.line i u x) h.integrableOn a.integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => l.line i u x) h.integrableOn p,zero_sub]

theorem integral : (∫ t, c.total t) = 0 := by
  unfold total
  rw [integral_finsetSum _ fun i _ => (c.bound i).integrable]
  refine Finset.sum_eq_zero fun j _ => ?_
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    rw [fubini j (c.bound j).integrable]
    simp only [integral_line,integral_zero]

end Current
end
end FromAxioms.TimeFlux
