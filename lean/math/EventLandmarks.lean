import math.EventMetric

/-!
# Recovering a wave chart by finite comparisons

A tuple of events specifies a candidate frame. No coordinate is attached
to any of them. The equations below use only their pair readings with
one another and with the event being located.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set
open scoped ContDiff

variable {E : Type*} {n : ℕ}

def gram (D : Table E) (o z w : E) := (D z o + D w o - D z w) / 2

namespace Wave

abbrev Point (n : ℕ) := ℝ × ℝ × (Fin n → ℝ)

def form (a : ℝ) (z : Point n) : ℝ :=
  2*z.1*z.2.1 + (∑ i, z.2.2 i ^ 2) + a*z.1^2

def interval (h : Point n → ℝ) (z w : Point n) : ℝ :=
  form ((h z + h w)/2) (z-w)

structure Profile (h : Point n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  axis : ∀ u v, h (u,v,0) = 0

def axis (i : Fin n) : Point n := (0,0,Pi.single i 1)

structure Marks (E : Type*) (n : ℕ) where
  origin : E
  partner : E
  plus : E
  minus : E
  basis : Fin n → E

namespace Marks
variable (M : Marks E n) (D : Table E)

def u (z : E) := gram D M.origin z M.partner

def height (z : E) := -2 * (gram D M.origin z M.plus + gram D M.origin z M.minus)

def v (z : E) :=
  (gram D M.origin z M.plus - gram D M.origin z M.minus - M.u D z * M.height D z) / 2

def x (z : E) (i : Fin n) :=
  gram D M.origin z (M.basis i) + M.height D (M.basis i) * (M.u D z)^2 / 4

def locate (z : E) : Point n := (M.u D z,M.v D z,M.x D z)

theorem smooth_height (p : E) : SmoothAt D p (M.height D) := by
  intro X _ _ c y _ hc
  have a (w : E) : ContDiffAt ℝ ∞ (fun t => gram D M.origin (c t) w) y :=
    (((hc _).add contDiffAt_const).sub (hc _)).div_const _
  exact contDiffAt_const.mul ((a _).add (a _))

theorem smooth (p : E) : SmoothAt D p (M.locate D) := by
  intro X _ _ c y e hc
  have a (w : E) : ContDiffAt ℝ ∞ (fun t => gram D M.origin (c t) w) y :=
    (((hc _).add contDiffAt_const).sub (hc _)).div_const _
  have b := M.smooth_height D p c y e hc
  exact (a _).prodMk ((((a _).sub (a _)).sub ((a _).mul b)).div_const _ |>.prodMk
    (contDiffAt_pi.mpr fun i => (a _).add ((contDiffAt_const.mul ((a _).pow 2)).div_const 4)))

theorem tendsto_height (p : E) :
    Tendsto (M.height D) (near D p) (𝓝 (M.height D p)) := by
  have g := (near_iff D (x := p)).mp tendsto_id
  have a (w : E) : Tendsto (fun z => gram D M.origin z w) (near D p)
      (𝓝 (gram D M.origin p w)) :=
    (((g _).add tendsto_const_nhds).sub (g _)).div_const _
  exact tendsto_const_nhds.mul ((a _).add (a _))

theorem tendsto (p : E) :
    Tendsto (M.locate D) (near D p) (𝓝 (M.locate D p)) := by
  have g := (near_iff D (x := p)).mp tendsto_id
  have a (w : E) : Tendsto (fun z => gram D M.origin z w) (near D p)
      (𝓝 (gram D M.origin p w)) :=
    (((g _).add tendsto_const_nhds).sub (g _)).div_const _
  have b := M.tendsto_height D p
  exact (a _).prodMk_nhds ((((a _).sub (a _)).sub ((a _).mul b)).div_const _ |>.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => (a _).add ((tendsto_const_nhds.mul ((a _).pow 2)).div_const 4)))

def pull (e : E ≃ Point n) : Marks E n where
  origin := e.symm 0
  partner := e.symm (0,1,0)
  plus := e.symm (1,0,0)
  minus := e.symm (-1,0,0)
  basis i := e.symm (axis i)

end Marks

theorem gram_eq {h : Point n → ℝ} (hh : Profile h) (z w : Point n) :
    gram (interval h) 0 z w = z.1*w.2.1 + z.2.1*w.1 + (∑ i, z.2.2 i * w.2.2 i)
      + ((h z + h w)/2)*z.1*w.1 - (h z*w.1^2 + h w*z.1^2)/4 := by
  have zero : h 0 = 0 := hh.axis 0 0
  have e : (∑ i, (z.2.2 i - w.2.2 i)^2) = (∑ i, z.2.2 i ^ 2)
      - 2 * (∑ i, z.2.2 i * w.2.2 i) + (∑ i, w.2.2 i ^ 2) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [gram,interval,form,zero,sub_zero,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,e]
  ring

variable {D : Table E} {h : Point n → ℝ} {e : E ≃ Point n}

theorem recover_gram (rep : ∀ z w, D z w = interval h (e z) (e w)) (z : E) (w : Point n) :
    gram D (Marks.pull e).origin z (e.symm w) = gram (interval h) 0 (e z) w := by
  simp only [gram,Marks.pull,rep,Equiv.apply_symm_apply]

theorem recover_height (hh : Profile h) (rep : ∀ z w, D z w = interval h (e z) (e w))
    (z : E) : (Marks.pull e).height D z = h (e z) := by
  change -2 * (gram D (Marks.pull e).origin z (e.symm (1,0,0)) +
    gram D (Marks.pull e).origin z (e.symm (-1,0,0))) = _
  simp only [recover_gram rep,gram_eq hh,hh.axis,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  ring

theorem recover_u (hh : Profile h) (rep : ∀ z w, D z w = interval h (e z) (e w))
    (z : E) : (Marks.pull e).u D z = (e z).1 := by
  change gram D (Marks.pull e).origin z (e.symm (0,1,0)) = _
  simp [recover_gram rep,gram_eq hh,hh.axis]

theorem recover (hh : Profile h) (rep : ∀ z w, D z w = interval h (e z) (e w))
    (z : E) : (Marks.pull e).locate D z = e z := by
  refine Prod.ext (recover_u hh rep z) (Prod.ext ?_ ?_)
  · change (gram D (Marks.pull e).origin z (e.symm (1,0,0)) -
      gram D (Marks.pull e).origin z (e.symm (-1,0,0)) -
      (Marks.pull e).u D z * (Marks.pull e).height D z) / 2 = _
    simp only [recover_gram rep,gram_eq hh,hh.axis,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
      recover_u hh rep,recover_height hh rep]
    ring
  · funext i
    change gram D (Marks.pull e).origin z (e.symm (axis i)) +
      (Marks.pull e).height D (e.symm (axis i)) * (Marks.pull e).u D z ^ 2 / 4 = _
    simp [recover_gram rep,gram_eq hh,recover_u hh rep,recover_height hh rep,axis,
      Pi.single_apply, mul_ite]

end Wave
end
end Theory.EventGeometry
