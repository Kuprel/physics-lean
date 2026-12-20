import math.TidalProbeCount
import math.WaveAxis

/-!
# Three frequency histories determine an exact wave metric

Fix the central ray, affine parameter and transverse frame of WaveAxis.
The probe is the quantization of the transverse Jacobi equation. For this
quadratic family the projected curvature also fixes the entire metric in
these coordinates. The electromagnetic polarization is not fixed.
-/

namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Matrix Curvature Raychaudhuri RayTransport JacobiEvolution
open scoped Matrix.Norms.Operator ContDiff

structure Profiles where
  a : Profile
  b : Profile
  p : Profile
  q : Profile
  κ : ℝ

namespace Profiles

variable (X Y : Profiles)

def wave := coupled X.a X.b X.p X.q X.κ

theorem extremal (χ : SmoothFn 4) :
    X.wave.patch.extremal 1 0 X.κ 0 0 (gauged X.a X.b χ) :=
  stationary X.a X.b X.p X.q X.κ χ

def field : Tidal 2 where
  K := tides X.wave
  symm := tidal_symmetric X.a X.b X.p X.q X.κ
  cont := by
    have ca := X.a.smooth.continuous
    have cb := X.b.smooth.continuous
    have cp := X.p.smooth.continuous
    have cq := X.q.smooth.continuous
    apply continuous_matrix
    intro i j
    simp_rw [wave, tidal_formula]
    fin_cases i <;> fin_cases j <;> simp [power] <;> fun_prop

theorem on_ray (t : ℝ) :
    screenTidal (rm X.wave.patch.g X.wave.patch.connection (axis t)) tangent crossAxis =
      X.field.K t :=
  projected X.a X.b X.p X.q X.κ t

private theorem same_field {F G : Tidal 2} (e : F.K = G.K) : F = G := by
  cases F; cases G; congr

theorem visible : X.field.K = Y.field.K ↔
    (∀ t, X.p.fn t = Y.p.fn t) ∧ (∀ t, X.q.fn t = Y.q.fn t) ∧
      ∀ t, X.κ * power X.a X.b t = Y.κ * power Y.a Y.b t :=
  tides_eq_iff X.a X.b X.p X.q X.κ Y.a Y.b Y.p Y.q Y.κ

private theorem height (x : Fin 4 → ℝ) :
    point x X.wave.H =
      X.p.fn (x 0) * (x 2 ^ 2 - x 3 ^ 2) + X.q.fn (x 0) * (2 * x 2 * x 3) -
      X.κ * power X.a X.b (x 0) / 4 * (x 2 ^ 2 + x 3 ^ 2) := by
  change X.p.fn (x 0) * (x 2 ^ 2 - x 3 ^ 2) + X.q.fn (x 0) * (2 * x 2 * x 3) -
    X.κ / 4 * (power X.a X.b (x 0) * (x 2 ^ 2 + x 3 ^ 2)) = _
  ring

private theorem same_wave {W Z : Wave (SmoothFn 4)} (d : W.δ = Z.δ) (h : W.H = Z.H) :
    W = Z := by
  cases W; cases Z; congr

/-- Coordinate equality of the full metrics, for this exact family only. -/
theorem metric_iff : X.wave.patch.g = Y.wave.patch.g ↔ X.field = Y.field := by
  constructor
  · intro h
    have e : X.wave.H + X.wave.H = Y.wave.H + Y.wave.H :=
      congrArg (fun g => g 0 0) h
    have hH : X.wave.H = Y.wave.H := by
      apply point_separates
      intro x
      have p := congrArg (point x) e
      rw [map_add,map_add] at p
      linarith
    apply same_field
    change tides X.wave = tides Y.wave
    rw [same_wave (show X.wave.δ = Y.wave.δ from rfl) hH]
  · intro h
    obtain ⟨p,q,a⟩ := (X.visible Y).mp (congrArg Tidal.K h)
    have hH : X.wave.H = Y.wave.H := by
      apply point_separates
      intro x
      rw [X.height, Y.height, p, q, a]
    exact congrArg metric hH

/-- The three data streams are Fourier powers of position densities at
(1,0), (0,1), (1,1), all with the same initial normalized Gaussian. -/
theorem three_iff_metric (s : ℝ) :
    (∀ t, ∀ i, X.field.reading s t (three i) = Y.field.reading s t (three i)) ↔
      X.wave.patch.g = Y.wave.patch.g := by
  rw [metric_iff]
  constructor
  · intro h
    apply same_field
    apply X.field.recovery s Y.field three_separate
    rintro t _ ⟨i,rfl⟩
    exact h t i
  · intro h
    rw [h]
    exact fun _ _ => rfl

/-- Every smooth symmetric tidal history of positive trace occurs for
any prescribed positive coupling. Take the second electric profile zero. -/
theorem realize {F : Tidal 2} (hs : ContDiff ℝ ∞ F.K)
    (hp : ∀ t, 0 < (F.K t).trace) {κ : ℝ} (hk : 0 < κ) :
    ∃ X : Profiles, X.κ = κ ∧ X.field = F := by
  have smooth (i j : Fin 2) : ContDiff ℝ ∞ (fun t => F.K t i j) := by
    let L : Screen 2 →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
    exact L.contDiff.comp hs
  have tr : ContDiff ℝ ∞ (fun t => (F.K t).trace) := by
    simpa only [trace, diag_apply, Fin.sum_univ_two] using (smooth 0 0).add (smooth 1 1)
  let a : Profile := ⟨fun t => Real.sqrt ((F.K t).trace / κ),
    (tr.div_const κ).sqrt (fun t => (div_pos (hp t) hk).ne')⟩
  let p : Profile := ⟨fun t => (F.K t 1 1 - F.K t 0 0) / 4,
    ((smooth 1 1).sub (smooth 0 0)).div_const 4⟩
  let q : Profile := ⟨fun t => -(F.K t 0 1) / 2, (smooth 0 1).neg.div_const 2⟩
  refine ⟨⟨a,Profile.const 0,p,q,κ⟩,rfl,same_field ?_⟩
  funext t
  change tides (coupled a (Profile.const 0) p q κ) t = F.K t
  have e : κ * power a (Profile.const 0) t = (F.K t).trace := by
    change κ * (Real.sqrt ((F.K t).trace / κ) ^ 2 + (0:ℝ)^2) = _
    rw [Real.sq_sqrt (div_pos (hp t) hk).le, zero_pow (by decide), add_zero,
      mul_div_cancel₀ _ hk.ne']
  rw [tidal_formula,e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p,q,trace,Fin.sum_univ_two] <;>
    linarith [(F.symm t).apply 0 1]

/-- No pair of fixed frequencies suffices, even with known positive
coupling, perfectly smooth data and unrestricted observation time. -/
theorem two_fail (s : ℝ) (w : Fin 2 → Probe 2) {κ : ℝ} (hk : 0 < κ) :
    ∃ X Y : Profiles, X.κ = κ ∧ Y.κ = κ ∧ X.wave.patch.g ≠ Y.wave.patch.g ∧
      X.field.K s ≠ Y.field.K s ∧
      ∀ t, ∀ i, X.field.reading s t (w i) = Y.field.reading s t (w i) := by
  obtain ⟨F,G,a,b,c,d,ne,h⟩ := indistinguishable s (two_insufficient w)
  obtain ⟨X,x,rfl⟩ := realize a (fun t => (c t).trace_pos) hk
  obtain ⟨Y,y,rfl⟩ := realize b (fun t => (d t).trace_pos) hk
  refine ⟨X,Y,x,y,fun e => ne ?_,ne,fun t i => h t _ ⟨i,rfl⟩⟩
  rw [(X.metric_iff Y).mp e]

/-- Even with every frequency, exchanging two different electric axes
can be undetectable. The field strengths themselves differ. -/
theorem polarization_hidden (κ : ℝ) :
    ∃ X Y : Profiles, X.κ = κ ∧ Y.κ = κ ∧
      Maxwell.fieldStrength (smoothD 4) (potential X.a X.b) ≠
        Maxwell.fieldStrength (smoothD 4) (potential Y.a Y.b) ∧
      X.wave.patch.g = Y.wave.patch.g ∧
      ∀ s t v, X.field.reading s t v = Y.field.reading s t v := by
  let z := Profile.const 0
  let u := Profile.const 1
  let X : Profiles := ⟨u,z,z,z,κ⟩
  let Y : Profiles := ⟨z,u,z,z,κ⟩
  have h : X.field = Y.field := by
    apply same_field
    rw [visible]
    exact ⟨fun _ => rfl, fun _ => rfl, fun t => by simp [X,Y,power,add_comm]⟩
  refine ⟨X,Y,rfl,rfl,?_,(X.metric_iff Y).mpr h,fun s t v => by rw [h]⟩
  rw [strength, strength]
  intro eq
  have bad : (1:ℝ) = 0 := congrArg (fun M => point (axis 0) (M 0 2)) eq
  exact one_ne_zero bad

end Profiles
end
end Theory.EinsteinGeometry.Wave
