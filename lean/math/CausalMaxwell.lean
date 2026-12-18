import math.RetardedMaxwell

/-!
# Maxwell's equations with a prescribed spacetime current

Use the flat (+,−,−,−) convention and c = 1. Pose the equations on
the field itself. Smooth compactly supported currents admit a causal
solution exactly when they are conserved. The retarded field is unique
even among solutions given without potentials or a gauge condition.
-/

namespace Theory.Retarded
noncomputable section
open MaxwellPotential Set
open scoped ContDiff

abbrev TwoField := Event → Event → Scalar

/-- Coordinate-free arguments are constant directions in Minkowski space.
Even without initially imposing linearity in each slot, the causal solution
will be the curl of an actual one-form. -/
structure FieldLaws (F : TwoField) (J : Covector) : Prop where
  regular : ∀ u v, ContDiff ℝ ∞ (F u v)
  skew : ∀ u v, F u v = -F v u
  closed : ∀ u v w, dir u (F v w) + dir v (F w u) + dir w (F u v) = 0
  source : ∀ v, traceM (fun u => dir u (F u v)) = component J v

variable {A B J : Covector} {F G : TwoField} {t : ℝ}

theorem potential_laws (ha : ContDiff ℝ ∞ A) (h : Maxwell A J) :
    FieldLaws (strength A) J :=
  ⟨smooth_strength ha, fun _ _ => by simp only [strength,neg_sub], homogeneous ha, h⟩

theorem dir_opp (u : Event) (f : Scalar) : dir u (-f) = -dir u f := by
  funext x
  simp [dir,fderiv_neg]

theorem dir_null (u : Event) : dir u 0 = 0 := by
  funext x
  change fderiv ℝ (fun _ : Event => (0:ℝ)) x u = 0
  rw [(hasFDerivAt_const 0 x).fderiv]
  rfl

namespace FieldLaws

theorem diagonal (h : FieldLaws F J) (u : Event) : F u u = 0 := by
  funext x
  have e : F u u x = -F u u x := congrFun (h.skew u u) x
  exact eq_zero_of_neg_eq e.symm

theorem cyclic (h : FieldLaws F J) (u v w : Event) :
    dir u (F v w) = dir v (F u w) - dir w (F u v) := by
  have e := h.closed u v w
  rw [h.skew w u, dir_opp] at e
  exact sub_eq_zero.mp (by rw [← e]; abel)

/-- The field equation forces continuity of the current, even if one
has supplied no regularity or conservation hypothesis about it. -/
theorem conserved (h : FieldLaws F J) : divergence J = 0 := by
  let D := fun u v => dir u (dir v (F v u))
  have swap (u v) : D u v = -D v u := by
    dsimp only [D]
    rw [commute (h.regular v u) u v, h.skew v u, dir_opp, dir_opp]
  have dia (u) : D u u = 0 := by simp only [D,h.diagonal,dir_null]
  have d (u) : dir u (component J u) = traceM (D u) := by
    rw [← h.source u]
    exact dir_trace (V := fun v => dir v (F v u))
      (fun v => smooth_dir v (h.regular v u)) u
  simp only [divergence,d,traceM,dia]
  rw [swap T X, swap T Y, swap T Z, swap X Y, swap X Z, swap Y Z]
  abel

/-- No gauge has been fixed. The curl of the current drives the wave
equation for each component of the field. -/
theorem driven (h : FieldLaws F J) (u v : Event) :
    wave (F u v) = strength J u v := by
  have d (w) : dir w (dir w (F u v)) =
      dir u (dir w (F w v)) - dir v (dir w (F w u)) := by
    rw [h.cyclic w u v, dir_sub (smooth_dir _ (h.regular w v)) (smooth_dir _ (h.regular w u)),
      commute (h.regular w v) w u, commute (h.regular w u) w v]
  rw [strength, ← h.source v, ← h.source u,
    dir_trace (V := fun w => dir w (F w v)) (fun w => smooth_dir w (h.regular w v)),
    dir_trace (V := fun w => dir w (F w u)) (fun w => smooth_dir w (h.regular w u))]
  simp only [wave,d,traceM]
  abel

theorem unique (h : FieldLaws F J) (g : FieldLaws G J)
    (hi : ∀ u v, Past t (F u v - G u v)) : F = G := by
  funext u v
  exact sub_eq_zero.mp (unique_zero ((h.regular u v).sub (g.regular u v)) (hi u v)
    (by rw [wave_sub (h.regular u v) (g.regular u v),h.driven,g.driven,sub_self]))

theorem integral (h : FieldLaws F J) (hj : ContDiff ℝ ∞ J)
    (hp : ∀ u v, Past t (F u v)) (hc : ∀ x : Event, x.1 < t → J x = 0) (u v : Event) :
    F u v = response (strength J u v) := by
  have p (a) : Past t (component J a) := fun x hx => by simp [component,hc _ hx]
  have q : Past t (strength J u v) := by
    intro x hx
    rw [strength,Pi.sub_apply,(p v).dir_zero u _ hx,(p u).dir_zero v _ hx,sub_zero]
  have r := smooth_strength hj u v
  apply sub_eq_zero.mp
  apply unique_zero (f := F u v - response (strength J u v)) ((h.regular u v).sub (response_smooth r q)) (t := t)
  · exact fun x hx => by rw [Pi.sub_apply,hp u v x hx,q.response_zero x hx,sub_self]
  · rw [wave_sub (h.regular u v) (response_smooth r q),h.driven,solves r q,sub_self]

end FieldLaws

def CausalField (J : Covector) (F : TwoField) :=
  FieldLaws F J ∧ ∀ u v, tsupport (F u v) ⊆ lit J

theorem past_field (hc : HasCompactSupport J) :
    ∃ t, (∀ x : Event, x.1 < t → J x = 0) ∧
      ∀ F, CausalField J F → ∀ u v, Past t (F u v) := by
  obtain ⟨t, ht⟩ := hc.isCompact.bddBelow_image continuous_fst.continuousOn
  refine ⟨t, fun x hx => ?_, fun F h u v x hx => ?_⟩
  · by_contra hn
    exact hx.not_ge (ht ⟨x,subset_tsupport J hn,rfl⟩)
  · by_contra hn
    obtain ⟨y,hy,he⟩ := h.2 u v (subset_tsupport _ (show x ∈ Function.support (F u v) from hn))
    exact hx.not_ge ((ht ⟨y,hy,rfl⟩).trans he.1)

theorem causal_unique (hc : HasCompactSupport J) (h : CausalField J F)
    (g : CausalField J G) : F = G := by
  obtain ⟨t,_,hp⟩ := past_field hc
  exact h.1.unique g.1 (t := t) fun u v x hx => by
    rw [Pi.sub_apply,hp _ h u v x hx,hp _ g u v x hx,sub_self]

/-- Necessary and sufficient condition on the source. -/
theorem causal_iff (hj : ContDiff ℝ ∞ J) (hc : HasCompactSupport J) :
    (∃! F, CausalField J F) ↔ divergence J = 0 := by
  constructor
  · rintro ⟨F,h,_⟩
    exact h.1.conserved
  · intro h
    obtain ⟨A,ha,hm,_,_,_,hs,_⟩ := retarded_maxwell hj hc h
    have hf : CausalField J (strength A) := ⟨potential_laws ha hm,hs⟩
    exact ⟨_,hf, fun _ hg => causal_unique hc hg hf⟩

/-- The retarded integral of the differentiated current gives the
physical field directly, without first solving for a potential. -/
def causalStrength (J : Covector) : TwoField := fun u v => response (strength J u v)

theorem causal_formula (hj : ContDiff ℝ ∞ J) (hc : HasCompactSupport J)
    (h : CausalField J F) : F = causalStrength J := by
  obtain ⟨t,ht,hp⟩ := past_field hc
  exact funext fun u => funext fun v => h.1.integral hj (hp F h) ht u v

theorem causal_solution (hj : ContDiff ℝ ∞ J) (hc : HasCompactSupport J)
    (h : divergence J = 0) : CausalField J (causalStrength J) := by
  obtain ⟨F,hF,_⟩ := (causal_iff hj hc).mpr h
  exact causal_formula hj hc hF ▸ hF

end
end Theory.Retarded
