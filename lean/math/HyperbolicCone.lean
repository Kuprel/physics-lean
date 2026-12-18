import math.HyperbolicDomain

/-!
# A smooth energy cut from the squared time separation

In a normal neighborhood the timelike side has positive squared proper
time. Its conormal is causal and points away from the vertex. The
smooth transition flattens the weight on the entire null boundary.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

def HomogeneousSpeed (c : Speed) :=
  ∀ p (r : ℝ), 0 ≤ r → ∀ v, c p (r • v) = r * c p v

structure NormalCone (c : Speed) (a : ℝ) (b : Event) (L : Set Event) where
  sigma : Scalar
  smooth : ContDiff ℝ ∞ sigma
  compact : HasCompactSupport sigma
  axis_pos : ∀ t ∈ uIcc a b.1, t ≠ b.1 → 0 < sigma (t,b.2)
  inside : ∀ p, p.1 ∈ uIcc a b.1 → 0 < sigma p → p ∈ L
  oriented : ∀ p, p.1 ∈ uIcc a b.1 → 0 < sigma p → (b.1-a)*dir T sigma p ≤ 0
  normal : ∀ p, p.1 ∈ uIcc a b.1 → 0 < sigma p →
    (c p (spatialGradient sigma p))^2 ≤ (dir T sigma p)^2

variable {c : Speed} {a : ℝ} {b : Event} {L : Set Event}

theorem tip {w : Scalar} (hab : a ≠ b.1)
    (h : ∀ t ∈ uIcc a b.1, t ≠ b.1 → 0 < w (t,b.2)) :
    b ∈ closure {p : Event | p.1 ∈ uIcc a b.1 ∧ 0 < w p} := by
  let f : ℝ → Event := fun t => (t,b.2)
  have m : MapsTo f (Ioo (min a b.1) (max a b.1))
      {p : Event | p.1 ∈ uIcc a b.1 ∧ 0 < w p} := by
    intro t ht
    have ht' : t ∈ uIcc a b.1 := ⟨ht.1.le,ht.2.le⟩
    refine ⟨ht',h t ht' (fun e => ?_)⟩
    rcases le_total a b.1 with l|l
    · exact ht.2.ne (e.trans (max_eq_right l).symm)
    exact ht.1.ne ((min_eq_right l).trans e.symm)
  have e : min a b.1 ≠ max a b.1 := by
    rcases hab.lt_or_gt with l|l <;> simp [l.le,l.ne]
  exact m.closure (continuous_id.prodMk continuous_const)
    (show b.1 ∈ closure _ from (closure_Ioo e).symm ▸ right_mem_uIcc)

theorem transition_rule {f : Scalar} (hf : ContDiff ℝ ∞ f) (p v) :
    dir v (smoothTransition ∘ f) p = deriv smoothTransition (f p) * dir v f p := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  rw [dir,((h.differentiable (by simp) (f p)).hasDerivAt.comp_hasFDerivAt p
    (hf.differentiable (by simp) p).hasFDerivAt).fderiv]
  rfl

def NormalCone.cut (N : NormalCone c a b L) (hc : HomogeneousSpeed c) (hab : a ≠ b.1) :
    Cut c a b L where
  weight := smoothTransition ∘ N.sigma
  smooth := smoothTransition.contDiff.comp N.smooth
  compact := HasCompactSupport.intro N.compact.isCompact (fun p hp =>
    smoothTransition.zero_of_nonpos (image_eq_zero_of_notMem_tsupport hp).le)
  nonneg _ := smoothTransition.nonneg _
  inside p ht hp := N.inside p ht
    (by_contra fun h => hp.ne' (smoothTransition.zero_of_nonpos (not_lt.mp h)))
  tilt p ht hp := by
    have h : 0 < N.sigma p :=
      by_contra fun e => hp.ne' (smoothTransition.zero_of_nonpos (not_lt.mp e))
    have e := N.oriented p ht h
    have q := (le_abs_self _).trans (sq_le_sq.mp (N.normal p ht h))
    have m := mul_le_mul_of_nonneg_left q (abs_nonneg (b.1-a))
    rw [← abs_mul,abs_of_nonpos e] at m
    let r := deriv smoothTransition (N.sigma p)
    have hr : 0 ≤ r := smoothTransition.monotone.deriv_nonneg
    have grad : spatialGradient (smoothTransition ∘ N.sigma) p =
        r • spatialGradient N.sigma p := funext fun _ => transition_rule N.smooth _ _
    rw [transition_rule N.smooth,grad,hc p r hr]
    change (b.1-a)*(r * _) + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left m hr]
  vertex := tip hab (fun t ht hn => smoothTransition.pos_of_pos (N.axis_pos t ht hn))

end
end Theory.Hyperbolic
