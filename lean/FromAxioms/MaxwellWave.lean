import FromAxioms.RetardedIntegral

/-!
# Maxwell's equations and the wave operator in Minkowski space

Potentials and currents are covectors. In signature (+,−,−,−),
`divergence` takes the four components with three minus signs.
The exterior derivative is the field strength.
-/
namespace FromAxioms.Retarded
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real
open scoped ContDiff
variable {f g : Event → ℝ}

theorem dir_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : Event) :
    dir u (f-g) = dir u f - dir u g := by
  funext x
  simp only [dir,fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    sub_apply,Pi.sub_apply]

def traceM (V : Event → Scalar) : Scalar := V T - V X - V Y - V Z

theorem dir_trace {V : Event → Scalar} (hv : ∀ u, ContDiff ℝ ∞ (V u)) (u : Event) :
    dir u (traceM V) = traceM (fun v => dir u (V v)) := by
  unfold traceM
  rw [dir_sub (f := V T - V X - V Y) (((hv T).sub (hv X)).sub (hv Y)) (hv Z),
    dir_sub (f := V T - V X) ((hv T).sub (hv X)) (hv Y),dir_sub (hv T) (hv X)]

theorem wave_dir (hf : ContDiff ℝ ∞ f) (u : Event) :
    wave (dir u f) = dir u (wave f) := by
  have hs (v) := smooth_dir v (smooth_dir v hf)
  change _ = dir u (traceM (fun v => dir v (dir v f)))
  rw [dir_trace hs]
  have h (v) : dir v (dir v (dir u f)) = dir u (dir v (dir v f)) := by
    rw [commute hf v u,commute (smooth_dir v hf) v u]
  simp only [wave,traceM,h]

theorem wave_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    wave (f-g) = wave f - wave g := by
  have h (u : Event) : dir u (dir u (f-g)) = dir u (dir u f) - dir u (dir u g) := by
    rw [dir_sub hf hg,dir_sub (smooth_dir u hf) (smooth_dir u hg)]
  simp only [wave,h]
  abel

theorem wave_trace {V : Event → Scalar} (hv : ∀ u, ContDiff ℝ ∞ (V u)) :
    wave (traceM V) = traceM (fun v => wave (V v)) := by
  unfold traceM
  rw [wave_sub (f := V T - V X - V Y) (((hv T).sub (hv X)).sub (hv Y)) (hv Z),
    wave_sub (f := V T - V X) ((hv T).sub (hv X)) (hv Y),wave_sub (hv T) (hv X)]

abbrev Covector := MaxwellPotential.One Event
def component (A : Covector) (v : Event) (x : Event) := A x v
def divergence (A : Covector) := traceM (fun u => dir u (component A u))
def strength (A : Covector) (u v : Event) : Scalar :=
  dir u (component A v) - dir v (component A u)

def Maxwell (A J : Covector) : Prop :=
  ∀ v, traceM (fun u => dir u (strength A u v)) = component J v

def Lorenz (A : Covector) := divergence A = 0

variable {A B J : Covector}

theorem smooth_component (h : ContDiff ℝ ∞ A) (v : Event) :
    ContDiff ℝ ∞ (component A v) := h.clm_apply contDiff_const

theorem smooth_strength (h : ContDiff ℝ ∞ A) (u v : Event) :
    ContDiff ℝ ∞ (strength A u v) :=
  (smooth_dir u (smooth_component h v)).sub (smooth_dir v (smooth_component h u))

theorem strength_eq_curl (h : ContDiff ℝ ∞ A) (x u v : Event) :
    strength A u v x = curl A x u v := by
  have hd (u v : Event) : dir u (component A v) x = fderiv ℝ A x u v := by
    have he := (h.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    unfold dir component
    rw [he.fderiv]
    simp
  simp only [strength,curl,Pi.sub_apply,hd]

theorem homogeneous (h : ContDiff ℝ ∞ A) (u v w : Event) :
    dir u (strength A v w) + dir v (strength A w u) + dir w (strength A u v) = 0 := by
  have hd (a b c) : dir a (strength A b c) = dir a (dir b (component A c)) -
      dir a (dir c (component A b)) :=
    dir_sub (smooth_dir _ (smooth_component h _)) (smooth_dir _ (smooth_component h _)) _
  rw [hd,hd,hd,commute (smooth_component h w) u v,commute (smooth_component h u) v w,
    commute (smooth_component h v) w u]
  abel


theorem divergence_smooth (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (divergence A) := by
  have hd (u) := smooth_dir u (smooth_component h u)
  exact (((hd T).sub (hd X)).sub (hd Y)).sub (hd Z)

theorem div_wave (h : ContDiff ℝ ∞ A) (sol : ∀ v, wave (component A v) = component J v) :
    wave (divergence A) = divergence J := by
  unfold divergence
  rw [wave_trace (V := fun v => dir v (component A v))
    (fun u => smooth_dir u (smooth_component h u))]
  simp only [wave_dir (smooth_component h _),sol]

theorem lorenz_reduction (h : ContDiff ℝ ∞ A) (hl : Lorenz A) :
    Maxwell A J ↔ ∀ v, wave (component A v) = component J v := by
  have he (v : Event) : traceM (fun u => dir u (strength A u v)) =
      wave (component A v) := by
    have hd (u) : dir u (strength A u v) = dir u (dir u (component A v)) -
        dir v (dir u (component A u)) := by
      rw [strength,dir_sub (smooth_dir _ (smooth_component h _))
        (smooth_dir _ (smooth_component h _)),commute (smooth_component h u) u v]
    have hg : dir v (divergence A) = 0 := by
      rw [show divergence A = 0 from hl]
      funext y
      change fderiv ℝ (fun _ : Event => (0:ℝ)) y v = 0
      rw [(hasFDerivAt_const 0 y).fderiv]; rfl
    calc
      _ = wave (component A v) - dir v (divergence A) := by
        simp only [hd,divergence,dir_trace (V := fun u => dir u (component A u))
          (fun u => smooth_dir u (smooth_component h u))]
        funext x
        simp only [traceM,wave,Pi.sub_apply]
        ring
      _ = _ := by rw [hg,sub_zero]
  simp only [Maxwell,he]

theorem lorenz_from_current (h : ContDiff ℝ ∞ A)
    (sol : ∀ v, wave (component A v) = component J v)
    (hc : divergence J = 0) {t : ℝ} (hp : ∀ v, Past t (component A v)) : Lorenz A := by
  apply unique_zero (t := t) (divergence_smooth h) _ ((div_wave h sol).trans hc)
  intro x hx
  have he (u : Event) := (hp u).dir_zero u x hx
  simp only [divergence,traceM,Pi.sub_apply,he,sub_zero]


end
end FromAxioms.Retarded
