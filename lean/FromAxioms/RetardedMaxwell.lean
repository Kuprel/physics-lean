import FromAxioms.MaxwellWave

/-!
# Uniqueness modulo a residual gauge transformation

Fix the incoming field strength on a past half-space. Gauge representatives
may differ there. The scalar generating their difference solves the free
wave equation.
-/
namespace FromAxioms.Retarded
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real
open scoped ContDiff
variable {A B J : Covector}

def SameIncoming (A B : Covector) :=
  ∃ t, ∀ u v, Past t (strength B u v - strength A u v)

theorem field_wave (h : ContDiff ℝ ∞ A) (hl : Lorenz A) (he : Maxwell A J) (u v) :
    wave (strength A u v) = strength J u v := by
  have sol := (lorenz_reduction h hl).mp he
  rw [strength,wave_sub (smooth_dir _ (smooth_component h _))
    (smooth_dir _ (smooth_component h _)),wave_dir (smooth_component h v),
    wave_dir (smooth_component h u),sol,sol]
  rfl

theorem field_unique (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (la : Lorenz A) (lb : Lorenz B) (ea : Maxwell A J) (eb : Maxwell B J)
    (hi : SameIncoming A B) (u v : Event) : strength B u v = strength A u v := by
  obtain ⟨t,ht⟩ := hi
  have hs : ContDiff ℝ ∞ (strength B u v - strength A u v) :=
    (smooth_strength hb _ _).sub (smooth_strength ha _ _)
  apply sub_eq_zero.mp
  apply unique_zero hs (ht u v)
  rw [wave_sub (smooth_strength hb _ _) (smooth_strength ha _ _),field_wave hb lb eb,
    field_wave ha la ea,sub_self]

theorem div_sub (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    divergence (B-A) = divergence B - divergence A := by
  have hd (u) : dir u (component (B-A) u) =
      dir u (component B u) - dir u (component A u) :=
    dir_sub (smooth_component hb u) (smooth_component ha u) u
  funext x
  simp only [divergence,traceM,hd,Pi.sub_apply]
  ring

theorem residual (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (la : Lorenz A) (lb : Lorenz B) (ea : Maxwell A J) (eb : Maxwell B J)
    (hi : SameIncoming A B) :
    ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ wave χ = 0 ∧ B - A = fderiv ℝ χ := by
  have h : ContDiff ℝ ∞ (B-A) := hb.sub ha
  have sym (x : Event) (_ : x ∈ univ) (u v : Event) :
      fderiv ℝ (B-A) x u v = fderiv ℝ (B-A) x v u := by
    have he := congrFun (field_unique ha hb la lb ea eb hi u v) x
    rw [strength_eq_curl ha,strength_eq_curl hb,curl,curl] at he
    rw [fderiv_sub (hb.differentiable (by simp) x) (ha.differentiable (by simp) x)]
    simp only [sub_apply]
    linarith
  obtain ⟨χ,hχ⟩ := (convex_univ (𝕜 := ℝ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (h.differentiable (by simp)).differentiableOn sym
  have he : fderiv ℝ χ = B - A := funext fun x => (hχ x (mem_univ x)).fderiv
  have hc : ContDiff ℝ ∞ χ := contDiff_infty_iff_fderiv.mpr
    ⟨fun x => (hχ x (mem_univ x)).differentiableAt,by rw [he]; exact h⟩
  refine ⟨χ,hc,?_,he.symm⟩
  change divergence (fderiv ℝ χ) = 0
  rw [he,div_sub ha hb,show divergence B = 0 from lb,show divergence A = 0 from la,sub_self]


end
end FromAxioms.Retarded

/-!
# A causal Lorenz-gauge solution for a compactly supported current

The Green integral is evaluated on a cone extending to a time strictly
before the support. Its value is independent of that truncation.
Both the potential and the field vanish off the union of future
null cones of the current support.
-/
namespace FromAxioms.Retarded
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real
open scoped ContDiff
variable {A J : Covector} {t : ℝ}

def fieldBulk (J : Covector) (x : Event) (z : ℝ × Plane) : Event →L[ℝ] ℝ :=
  sin z.2.1 • (z.1 • J (onCone x z.1 z.2))

def potential (J : Covector) (t : ℝ) (x : Event) : Event →L[ℝ] ℝ :=
  (4*π)⁻¹ • ∫ z in domain (max 0 (x.1-t+1)), fieldBulk J x z ∂coneMeasure

theorem component_potential (hj : ContDiff ℝ ∞ J) (ht : ∀ x : Event, x.1 < t → J x = 0)
    (v : Event) : component (potential J t) v = response (component J v) := by
  funext x
  let R := max 0 (x.1-t+1)
  have hl : x.1 - R < t := by unfold R; linarith [le_max_right (0:ℝ) (x.1-t+1)]
  have hp : Past t (component J v) := fun y hy => by simp [component,ht y hy]
  have hh : Continuous (fun z : ℝ × Plane => onCone x z.1 z.2) := by
    have hn := smooth_shift.continuous
    unfold onCone
    fun_prop
  have hi : IntegrableOn (fieldBulk J x) (domain R) coneMeasure :=
    ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).smul
      (continuous_fst.smul (hj.continuous.comp hh))).continuousOn.integrableOn_compact
        (compact_domain R)
  rw [truncate (smooth_component hj v) hp x hl]
  unfold component potential
  rw [smul_apply,ContinuousLinearMap.integral_apply hi]
  simp [cut,bulk,density,fieldBulk,R]

def lit (J : Covector) := {x | ∃ y ∈ tsupport J, PastNull x y}

theorem closed_lit (hc : HasCompactSupport J) : IsClosed (lit J) := by
  have h : IsClosed {z : Event × Event | PastNull z.1 z.2} :=
    (isClosed_le (continuous_fst.comp continuous_snd)
      (continuous_fst.comp continuous_fst)).inter
      (isClosed_eq (radius_smooth.continuous.comp (continuous_snd.snd.sub continuous_fst.snd))
        ((continuous_fst.fst.sub continuous_snd.fst).pow 2))
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx
  have hz : {x} ×ˢ tsupport J ⊆ {z : Event × Event | PastNull z.1 z.2}ᶜ := by
    rintro ⟨w,y⟩ ⟨hw,hy⟩ e
    exact hx ⟨y,hy,(show w = x from hw) ▸ (show PastNull w y from e)⟩
  obtain ⟨u,v,hu,_,hxu,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hc.isCompact h.isOpen_compl hz
  refine ⟨u,?_,hu,hxu (mem_singleton _)⟩
  rintro w hw ⟨y,hy,he⟩
  exact huv (show (w,y) ∈ u ×ˢ v from ⟨hw,hv hy⟩) he

theorem support_potential (hc : HasCompactSupport J) (hj : ContDiff ℝ ∞ J)
    (ht : ∀ x : Event, x.1 < t → J x = 0) :
    tsupport (potential J t) ⊆ lit J := by
  refine closure_minimal ?_ (closed_lit hc)
  intro x hx
  by_contra hn
  change potential J t x ≠ 0 at hx
  apply hx
  apply ContinuousLinearMap.ext
  intro v
  change component (potential J t) v x = 0
  rw [component_potential hj ht]
  apply causal
  intro y hy
  have hz : J y = 0 := by
    by_contra he
    exact hn ⟨y,subset_tsupport J (show y ∈ Function.support J from he),hy⟩
  simp [component,hz]

theorem support_strength (ha : ContDiff ℝ ∞ A) (u v : Event) :
    tsupport (strength A u v) ⊆ tsupport A := by
  refine Subset.trans (closure_minimal ?_ (isClosed_tsupport (fderiv ℝ A)))
    (tsupport_fderiv_subset ℝ)
  intro x hx
  by_contra hn
  have hz : fderiv ℝ A x = 0 := by
    by_contra he
    exact hn (subset_tsupport _ (show x ∈ Function.support (fderiv ℝ A) from he))
  exact hx (by simp [strength_eq_curl ha,curl,hz])


/-- Existence, both Maxwell equations, Lorenz gauge, causal support and
uniqueness modulo a free gauge wave at fixed incoming field. -/
theorem retarded_maxwell (hj : ContDiff ℝ ∞ J) (hc : HasCompactSupport J)
    (conserved : divergence J = 0) :
    ∃ A : Covector, ContDiff ℝ ∞ A ∧ Maxwell A J ∧ Lorenz A ∧
      (∀ u v w, dir u (strength A v w) + dir v (strength A w u) + dir w (strength A u v) = 0) ∧
      tsupport A ⊆ lit J ∧ (∀ u v, tsupport (strength A u v) ⊆ lit J) ∧
      (∀ v, component A v = response (component J v)) ∧
      ∀ B : Covector, ContDiff ℝ ∞ B → Maxwell B J → Lorenz B → SameIncoming A B →
        ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ wave χ = 0 ∧ B - A = fderiv ℝ χ := by
  obtain ⟨t,ht⟩ := cutoff hc
  let A := potential J t
  have hp (v) : Past t (component J v) := fun x hx => by simp [component,ht x hx]
  have he (v) : component A v = response (component J v) := component_potential hj ht v
  have ha : ContDiff ℝ ∞ A := by
    apply contDiff_clm_apply_iff.mpr
    intro v
    change ContDiff ℝ ∞ (component A v)
    rw [he]
    exact response_smooth (smooth_component hj _) (hp v)
  have hs (v) : wave (component A v) = component J v := by
    rw [he,solves (smooth_component hj v) (hp v)]
  have hl := lorenz_from_current (t := t) ha hs conserved
    (fun v => by rw [he]; exact (hp v).response_zero)
  have hm := (lorenz_reduction ha hl).mpr hs
  have hn := support_potential hc hj ht
  exact ⟨A,ha,hm,hl,homogeneous ha,hn,fun u v => (support_strength ha u v).trans hn,he,
    fun _ hb eb lb hi => residual ha hb hl lb hm eb hi⟩


end
end FromAxioms.Retarded
