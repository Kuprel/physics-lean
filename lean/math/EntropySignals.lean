import math.EntropyReadings
import math.SealedReadings

/-!
# Smooth finite statistics and calibrated entropy differences

Only the logarithmic scores have to be smooth. Normalization, positivity
and the entropy derivative follow from finite-dimensional calculus. A
relative entropy reading needs only a limit of the cost minus the change.
The two terms need not converge separately.
-/

noncomputable section
namespace Theory.EntropyReadings
open Set Filter Topology Real Shannon

variable {n : ℕ}

def probabilities (u : Fin n → ℝ) (i : Fin n) :=
  exp (u i) / ∑ j, exp (u j)

theorem partition_pos (u : Fin n → ℝ) (i : Fin n) : 0 < ∑ j, exp (u j) :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨i, Finset.mem_univ _⟩

theorem probabilities_pos (u : Fin n → ℝ) (i : Fin n) :
    0 < probabilities u i :=
  div_pos (exp_pos _) (partition_pos u i)

theorem probabilities_total (u : Fin n → ℝ) (hn : 0 < n) :
    ∑ i, probabilities u i = 1 := by
  unfold probabilities
  rw [← Finset.sum_div, div_self (partition_pos u ⟨0,hn⟩).ne']

theorem probabilities_smooth {u : ℝ → Fin n → ℝ}
    (h : ∀ i, ContDiff ℝ 1 (fun x => u x i)) (i : Fin n) :
    ContDiff ℝ 1 (fun x => probabilities (u x) i) :=
  (h i).exp.div (ContDiff.sum fun j _ => (h j).exp)
    (fun x => (partition_pos (u x) i).ne')

theorem probabilities_log {p : Fin n → ℝ} (pos : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1) :
    probabilities (fun i => log (p i)) = p := by
  funext i
  simp only [probabilities,exp_log (pos _),total,div_one]

/-- A score representation is equivalent to the normalized profile,
including when the gain vanishes. -/
theorem profile_iff_scores (s : ℝ → ℝ) :
    profile s ↔ ∃ (n : ℕ) (u : ℝ → Fin (n+1) → ℝ) (g b : ℝ),
      (∀ i, ContDiff ℝ 1 (fun x => u x i)) ∧
      ∀ x, s x = g * shannon 1 (probabilities (u x)) + b := by
  constructor
  · rintro ⟨n,p,g,b,h,hp,total,eq⟩
    cases n with
    | zero => have h0 := total 0; simp at h0
    | succ n =>
      refine ⟨n,fun x i => log (p x i),g,b,fun i =>
        (h i).log fun x => (hp x i).ne',fun x => ?_⟩
      rw [probabilities_log (hp x) (total x),eq x]
  · rintro ⟨n,u,g,b,h,eq⟩
    exact ⟨n+1,fun x => probabilities (u x),g,b,probabilities_smooth h,
      fun x => probabilities_pos _,fun x => probabilities_total _ (Nat.succ_pos _),eq⟩

/-- For any differentiable normalized path, the terms without logarithms
cancel. No stationarity or equation of motion is needed. -/
theorem entropy_derivative {p : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {x : ℝ}
    (pos : ∀ i, 0 < p x i) (total : ∀ y, ∑ i, p y i = 1)
    (d : ∀ i, HasDerivAt (fun y => p y i) (v i) x) :
    HasDerivAt (fun y => shannon 1 (p y)) (-∑ i, v i * log (p x i)) x := by
  have dz : ∑ i, v i = 0 := by
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ => d i
    simp only [total] at h
    exact h.unique (hasDerivAt_const x (1 : ℝ))
  have term (i : Fin n) :
      HasDerivAt (fun y => p y i * log (p y i)) (v i * log (p x i) + v i) x := by
    have h := (d i).mul ((d i).log (pos i).ne')
    rw [mul_div_cancel₀ _ (pos i).ne'] at h
    exact h
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ => term i
  simpa [shannon,Finset.sum_add_distrib,dz] using! h.neg

/-- Every two-channel limit determines the limit of its gap. -/
theorem gap_of_comparison {s k : ℝ} (lab : comparison s k) :
    SealedReadings.productionTest (k-s) := by
  obtain ⟨p,w,pos,hs,hk⟩ := lab
  exact ⟨p,w,pos,by simpa only [mul_sub] using hk.sub hs⟩

/-- Logarithmic gains let the scale vary by resolution without a sign premise. -/
theorem gap_iff (d : ℝ) :
    SealedReadings.productionTest d ↔ ∃ (p : ℕ → Probe) (u : ℕ → ℝ),
      Tendsto (fun n => exp (u n) * ((p n).cost - (p n).change)) atTop (𝓝 d) := by
  constructor
  · rintro ⟨p,w,pos,h⟩
    exact ⟨p,fun n => log (w n),by simpa only [exp_log (pos _)] using h⟩
  · rintro ⟨p,u,h⟩
    exact ⟨p,fun n => exp (u n),fun n => exp_pos _,h⟩

theorem bound_of_gap {s k : ℝ} (gap : SealedReadings.productionTest (k-s)) :
    s ≤ k :=
  sub_nonneg.mp (SealedReadings.second_law gap)

theorem rate_of_gaps {s : ℝ → ℝ} {x k d : ℝ} {b : ℝ → ℝ}
    (der : HasDerivAt s d x) (lim : Tendsto b (𝓝[>] 0) (𝓝 k))
    (gaps : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      SealedReadings.productionTest (h*b h - (s (x+h) - s x))) : d ≤ k := by
  apply le_of_tendsto_of_tendsto der.tendsto_slope_zero_right lim
  filter_upwards [gaps,self_mem_nhdsWithin] with h test hp
  rw [smul_eq_mul,inv_mul_le_iff₀ (show 0 < h from hp)]
  exact bound_of_gap test

end Theory.EntropyReadings

namespace Theory
open Set MeasureTheory Real LightSheets MetricLightSheets Spacelike
  EinsteinSheet EntropyReadings RayTransport Rays

/-- Recompute the auxiliary slope from the entropy profile. -/
def LightSheets.Beam.withRate (B : Beam) : Beam := { B with ds := deriv B.s }

def MetricLightSheets.Matter.withRate (m : Matter) : Matter :=
  { m with rate := deriv m.flux }

theorem LightSheets.Beam.entropy_withRate (B : Beam) (L : ℝ) :
    B.withRate.entropy L = B.entropy L := rfl

theorem LightSheets.Beam.rate_unique {B : Beam} {G ℏ L x : ℝ}
    (h : B.Conditions G ℏ L) (hx : x ∈ Ioo 0 L) :
    B.ds x = B.withRate.ds x :=
  (h.rate x hx).deriv.symm

/-- A sweep depends only on the area and the flux on the diagonal.
Replacing the stored slopes preserves every balance measurement. -/
def Spacelike.Sweep.withRates {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (D : Sweep μ) : Sweep μ where
  B y := (D.B y).withRate
  L := D.L
  j := D.j
  length := D.length
  localLaw := D.localLaw.mono fun _ h =>
    ⟨h.length,h.time_cont,h.space_cont,h.dt_cont,h.dx_cont,h.side_cont,
      h.time_deriv,h.space_deriv,h.future,h.second,h.jacobian,h.normal⟩
  finiteSlice := D.finiteSlice
  finiteProduction := D.finiteProduction
  finiteEnd := D.finiteEnd
  finiteSide := D.finiteSide
  finiteArea := D.finiteArea

theorem EntropyReadings.optical_conditions {B : Beam} {G ℏ L : ℝ}
    (geom : OpticsTest B G L) (diff : Differentiable ℝ B.s)
    (cut : B.s 0 ≤ -Raychaudhuri.expansion B.J B.V 0 / (4 * (G * ℏ)))
    (bound : ∀ x ∈ Ioo 0 L, deriv B.s x ≤ 2 * π / ℏ * B.energy x) :
    B.withRate.Conditions G ℏ L :=
  ⟨⟨geom.length,geom.riemann,geom.einstein,geom.deviation,geom.regular,
    geom.twistFree,diff.continuous.continuousOn,fun t _ => (diff t).hasDerivAt,bound⟩,cut⟩

theorem EntropyReadings.stationary_flux {a : Arc} {m : Matter} {G ℏ L : ℝ}
    (field : source a m G L) (diff : Differentiable ℝ m.flux)
    (cut : m.flux 0 ≤ 0) (bound : ∀ t ∈ Ioo 0 L,
      deriv m.flux t ≤ 2 * π / ℏ * Horizon.quad (m.stress t) (a.v t)) :
    StationaryFlux a m.withRate G ℏ L :=
  ⟨field,diff.continuous.continuousOn,fun t _ => (diff t).hasDerivAt,bound,cut⟩

end Theory
