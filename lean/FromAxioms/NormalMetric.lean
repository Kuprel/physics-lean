import FromAxioms.ChartTaylor

/-!
# Exponential normal coordinates

Start with the exponential map in an arbitrary chart. Its defining
conditions are the initial velocities and the affinely parametrized
geodesic equation. The inverse function theorem constructs the chart.
The connection is transformed with the inhomogeneous second derivative
term, which cancels the acceleration of each exponential ray.
-/

namespace FromAxioms.NormalCoordinates
noncomputable section
open Filter Topology Asymptotics
open scoped ContDiff
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {Γ : V → V →L[ℝ] V →L[ℝ] V} {g : V → V →L[ℝ] V →L[ℝ] ℝ}

theorem ray {f : V → W} {v : V} {t : ℝ} (hf : DifferentiableAt ℝ f (t • v)) :
    HasDerivAt (fun r : ℝ => f (r • v)) (fderiv ℝ f (t • v) v) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (along v t)

theorem ray_zero {f : V → W} (hf : DifferentiableAt ℝ f 0) (v : V) :
    HasDerivAt (fun r : ℝ => f (r • v)) (fderiv ℝ f 0 v) 0 := by
  simpa using ray (t := 0) (v := v) (by simpa using hf : DifferentiableAt ℝ f ((0:ℝ) • v))

def Normal (Γ : V → V →L[ℝ] V →L[ℝ] V) :=
  ∀ v, ∀ᶠ t : ℝ in 𝓝 0, Γ (t • v) v v = 0

structure Exponential (Γ : V → V →L[ℝ] V →L[ℝ] V) (e : V → V) : Prop where
  smooth : ContDiffAt ℝ 4 e 0
  initial : ∀ v, HasDerivAt (fun t : ℝ => e (t • v)) v 0
  geodesic : ∀ v, ∀ᶠ t : ℝ in 𝓝 0,
    HasDerivAt (fun r : ℝ => fderiv ℝ e (r • v) v)
      (-(Γ (e (t • v)) (fderiv ℝ e (t • v) v) (fderiv ℝ e (t • v) v))) t

variable {e : V → V}

theorem Exponential.identity (h : Exponential Γ e) :
    HasFDerivAt e (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap 0 := by
  have hd := h.smooth.differentiableAt (by decide)
  have he : fderiv ℝ e 0 = (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => (ray_zero hd v).unique (h.initial v)
  exact he ▸ hd.hasFDerivAt

def pulled (Γ : V → V →L[ℝ] V →L[ℝ] V) (e q : V → V) (x : V) : V →L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.postcomp V (fderiv ℝ q (e x))).comp
    (fderiv ℝ (fderiv ℝ e) x + (Γ (e x)).bilinearComp (fderiv ℝ e x) (fderiv ℝ e x))

theorem Exponential.normal (h : Exponential Γ e) (q : V → V) : Normal (pulled Γ e q) := by
  intro v
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (along v 0).continuousAt.tendsto
  have hd : ContDiffAt ℝ 3 (fderiv ℝ e) 0 := h.smooth.fderiv_right le_rfl
  filter_upwards [h.geodesic v,ht.eventually (hd.eventually (by decide))] with t hu hw
  have hh := (ray (v := v) (t := t) (hw.differentiableAt (by decide))).clm_apply
    (hasDerivAt_const t v)
  have he := hh.unique hu
  rw [map_zero,add_zero] at he
  change fderiv ℝ q _ (fderiv ℝ (fderiv ℝ e) (t • v) v v +
    Γ (e (t • v)) (fderiv ℝ e (t • v) v) (fderiv ℝ e (t • v) v)) = _
  rw [he,neg_add_cancel,map_zero]

theorem Exponential.chart [CompleteSpace V] (h : Exponential Γ e) :
    ∃ c : OpenPartialHomeomorph V V, (⇑c = e) ∧ (0:V) ∈ c.source ∧
      ContDiffAt ℝ 4 c.symm (e 0) ∧ Normal (pulled Γ e c.symm) := by
  refine ⟨h.smooth.toOpenPartialHomeomorph e h.identity (by decide),rfl,
    h.smooth.mem_toOpenPartialHomeomorph_source h.identity (by decide),?_,h.normal _⟩
  exact h.smooth.to_localInverse h.identity (by decide)


end
end FromAxioms.NormalCoordinates

/-! ## Connection and curvature at the center of a normal chart -/

namespace FromAxioms.NormalCoordinates
noncomputable section
open Filter Topology Asymptotics
open scoped ContDiff
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {Γ : V → V →L[ℝ] V →L[ℝ] V} {g : V → V →L[ℝ] V →L[ℝ] ℝ}

variable {X Y Z U : V}

/-- R(X,Y) = [∇_X,∇_Y] on constant coordinate vector fields at zero. -/
def curvature (Γ : V → V →L[ℝ] V →L[ℝ] V) (X Y : V) : V →L[ℝ] V :=
  fderiv ℝ Γ 0 X Y - fderiv ℝ Γ 0 Y X +
    ((Γ 0 X).comp (Γ 0 Y) - (Γ 0 Y).comp (Γ 0 X))

def TorsionFree (Γ : V → V →L[ℝ] V →L[ℝ] V) :=
  ∀ᶠ x in 𝓝 0, ∀ u v, Γ x u v = Γ x v u

theorem apply_const {f : ℝ → V →L[ℝ] W} {f' : V →L[ℝ] W} {t : ℝ}
    (h : HasDerivAt f f' t) (u : V) : HasDerivAt (fun a => f a u) (f' u) t := by
  simpa using h.clm_apply (hasDerivAt_const t u)

theorem torsion_jet (hd : DifferentiableAt ℝ Γ 0) (ht : TorsionFree Γ) (x u v : V) :
    fderiv ℝ Γ 0 x u v = fderiv ℝ Γ 0 x v u := by
  have h := ray_zero (f := Γ) hd x
  have hs : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    simpa using (along x 0).continuousAt.tendsto
  apply (apply_const (apply_const h u) v).unique
  exact (apply_const (apply_const h v) u).congr_of_eventuallyEq
    ((hs.eventually ht).mono fun _ he => he u v)

theorem Normal.vanish (hn : Normal Γ) (ht : TorsionFree Γ) : Γ 0 = 0 := by
  have h (x : V) : Γ 0 x x = 0 := by simpa using (hn x).self_of_nhds
  ext u v
  have he := h (u+v)
  simp only [map_add,add_apply,h u,h v,ht.self_of_nhds v u,zero_add,add_zero] at he
  exact (smul_right_injective V (two_ne_zero (α := ℝ))) (by
    simp only [two_smul,he,zero_apply,add_zero])

theorem Normal.radial (hn : Normal Γ) (hd : DifferentiableAt ℝ Γ 0) (v : V) :
    fderiv ℝ Γ 0 v v v = 0 := by
  have h := apply_const (apply_const (ray_zero (f := Γ) hd v) v) v
  exact h.unique ((hasDerivAt_const 0 (0:V)).congr_of_eventuallyEq (hn v))

/-- The first jet of the connection in two equal radial directions. -/
theorem Normal.jet (hn : Normal Γ) (hd : DifferentiableAt ℝ Γ 0) (ht : TorsionFree Γ)
    (x u : V) :
    (3:ℝ) • fderiv ℝ Γ 0 x x u = -curvature Γ u x x := by
  have hp := hn.radial hd (u+x)
  have hm := hn.radial hd (u-x)
  have he := congrArg₂ (· + ·) hp hm
  simp only [map_add,map_sub,add_apply,sub_apply,hn.radial hd u,hn.radial hd x,
    torsion_jet hd ht x u x,torsion_jet hd ht u x u] at he
  simp only [curvature,hn.vanish ht,sub_apply,add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,sub_zero,add_zero]
  apply smul_right_injective V (two_ne_zero (α := ℝ))
  dsimp only
  rw [torsion_jet hd ht x u x]
  linear_combination (norm := module) he


end
end FromAxioms.NormalCoordinates

/-! ## The Hessian of the metric and its remainder -/

namespace FromAxioms.NormalCoordinates
noncomputable section
open Filter Topology Asymptotics
open scoped ContDiff
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {Γ : V → V →L[ℝ] V →L[ℝ] V} {g : V → V →L[ℝ] V →L[ℝ] ℝ}

def component (g : V → V →L[ℝ] V →L[ℝ] ℝ) (u v x : V) := g x u v

structure Compatible (g : V → V →L[ℝ] V →L[ℝ] ℝ) (Γ : V → V →L[ℝ] V →L[ℝ] V) :
    Prop where
  symmetric : ∀ u v, g 0 u v = g 0 v u
  metric : ContDiffAt ℝ 3 g 0
  regular : DifferentiableAt ℝ Γ 0
  torsion : TorsionFree Γ
  rule : ∀ᶠ x in 𝓝 0, ∀ u v w,
    fderiv ℝ (component g v w) x u = g x (Γ x u v) w + g x v (Γ x u w)

theorem Compatible.smooth (h : Compatible g Γ) (u v : V) :
    ContDiffAt ℝ 3 (component g u v) 0 :=
  (h.metric.clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem Compatible.first (h : Compatible g Γ) (hn : Normal Γ) (u v : V) :
    fderiv ℝ (component g u v) 0 = 0 := by
  ext x
  simp only [h.rule.self_of_nhds,hn.vanish h.torsion,zero_apply,map_zero,add_zero]

theorem Compatible.second (h : Compatible g Γ) (hn : Normal Γ) (x y u v : V) :
    fderiv ℝ (fderiv ℝ (component g u v)) 0 x y =
      g 0 (fderiv ℝ Γ 0 x y u) v + g 0 u (fderiv ℝ Γ 0 x y v) := by
  have h₂ : ContDiffAt ℝ 2 (fderiv ℝ (component g u v)) 0 :=
    (h.smooth u v).fderiv_right le_rfl
  have lhs := apply_const (ray_zero (f := fderiv ℝ (component g u v))
    (h₂.differentiableAt (by decide)) x) y
  have hg := ray_zero (f := g) (h.metric.differentiableAt (by decide)) x
  have he := apply_const (ray_zero (f := Γ) h.regular x) y
  have rhs := (apply_const (hg.clm_apply (apply_const he u)) v).add
    ((apply_const hg u).clm_apply (apply_const he v))
  simp only [zero_smul,hn.vanish h.torsion,zero_apply,map_zero,zero_add] at rhs
  have hs : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    simpa using (along x 0).continuousAt.tendsto
  exact lhs.unique (rhs.congr_of_eventuallyEq ((hs.eventually h.rule).mono fun _ e => e y u v))

theorem Compatible.skew (h : Compatible g Γ) (hn : Normal Γ) (x y u v : V) :
    g 0 (curvature Γ x y u) v + g 0 (curvature Γ x y v) u = 0 := by
  have he := (h.smooth u v).isSymmSndFDerivAt (by norm_num) x y
  simp only [h.second hn] at he
  rw [h.symmetric u,h.symmetric u (fderiv ℝ Γ 0 y x v)] at he
  simp only [curvature,hn.vanish h.torsion,sub_apply,add_apply,
    ContinuousLinearMap.comp_apply,zero_apply,sub_zero,add_zero,map_sub]
  linarith

theorem Compatible.tidal (h : Compatible g Γ) (hn : Normal Γ) (u x v : V) :
    g 0 (curvature Γ u x x) v = g 0 (curvature Γ v x x) u := by
  have he : curvature Γ u x v - curvature Γ v x u = curvature Γ u v x := by
    simp only [curvature,hn.vanish h.torsion,sub_apply,add_apply,
      ContinuousLinearMap.comp_apply,zero_apply,sub_zero,add_zero,
      torsion_jet h.regular h.torsion u x v,torsion_jet h.regular h.torsion x u v,
      torsion_jet h.regular h.torsion v x u]
    abel
  have ht := congrArg (fun z => g 0 z x) he
  simp only [map_sub,sub_apply] at ht
  linarith [h.skew hn u x x v,h.skew hn v x x u,h.skew hn u v x x]


theorem Compatible.coefficient (h : Compatible g Γ) (hn : Normal Γ) (u v x : V) :
    fderiv ℝ (fderiv ℝ (component g u v)) 0 x x =
      -(2/3:ℝ) * g 0 (curvature Γ u x x) v := by
  rw [h.second hn,h.symmetric u]
  have e (a b : V) := congrArg (fun z => g 0 z b) (hn.jet h.regular h.torsion x a)
  simp only [map_smul,smul_apply,smul_eq_mul,map_neg,neg_apply] at e
  linarith [e u v,e v u,h.tidal hn u x v]

/-- The normal-coordinate expansion in any two coordinate directions,
with curvature evaluated at the center and a uniform cubic error. -/
theorem metric_expansion (h : Compatible g Γ) (hn : Normal Γ) (u v : V) :
    (fun x => g x u v - (g 0 u v - g 0 (curvature Γ u x x) v / 3))
      =O[𝓝 0] (fun x => ‖x‖ ^ 3) := by
  apply (cubic (h.smooth u v)).congr_left
  intro x
  rw [h.first hn,h.coefficient hn,zero_apply,sub_zero,smul_eq_mul,component,component]
  ring

theorem exponential_metric {A : V → V →L[ℝ] V →L[ℝ] V} {e : V → V}
    (he : Exponential A e) (q : V → V) (h : Compatible g (pulled A e q)) (u v : V) :
    (fun x => g x u v - (g 0 u v - g 0 (curvature (pulled A e q) u x x) v / 3))
      =O[𝓝 0] (fun x => ‖x‖ ^ 3) :=
  metric_expansion h (he.normal q) u v


/-- Use the inverse chart of the exponential itself. The coefficients
g here are those of the metric in these coordinates. -/
theorem normal_coordinates [CompleteSpace V] {e : V → V} (he : Exponential Γ e) :
    ∃ c : OpenPartialHomeomorph V V, (⇑c = e) ∧ (0:V) ∈ c.source ∧
      ContDiffAt ℝ 4 c.symm (e 0) ∧
      ∀ g, Compatible g (pulled Γ e c.symm) → ∀ u v : V,
        (fun x => g x u v - (g 0 u v - g 0 (curvature (pulled Γ e c.symm) u x x) v / 3))
          =O[𝓝 0] (fun x => ‖x‖ ^ 3) := by
  obtain ⟨c,hc,h₀,hs,hn⟩ := he.chart
  exact ⟨c,hc,h₀,hs,fun _ h => metric_expansion h hn⟩


end
end FromAxioms.NormalCoordinates
