import FromAxioms.ThermalInterval

/-!
# Branch-point weights and the normalized twist correlation

Work on a positive radial line in the local branch coordinate z.
Conformal inputs are the vacuum stress transformation with coefficient
c/12, the dilation Ward identity, and the primary transformation at
both endpoints. An interval-independent normalization is fixed at the
cutoff. See Calabrese and Cardy, arXiv:0905.4013, sections 2 and 3.
-/
namespace FromAxioms.TwistWeights
open Real Set Filter Topology ThermalInterval
noncomputable section

def logDerivative (f : ℝ → ℝ) := deriv (fun x => log (deriv f x))
def schwarzian (f : ℝ → ℝ) (x : ℝ) :=
  deriv (logDerivative f) x - (logDerivative f x)^2/2

theorem power_log {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    logDerivative (fun z => z^a) x = (a-1)/x := by
  have he : (fun z => log (deriv (fun t : ℝ => t^a) z)) =ᶠ[𝓝 x]
      (fun z => log a + log z * (a-1)) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    have hp : 0 < z := hz
    rw [(Real.hasDerivAt_rpow_const (p:=a) (Or.inl hp.ne')).deriv,
      log_mul ha.ne' (by positivity),log_rpow hp,mul_comm]
  rw [logDerivative,he.deriv_eq,(((Real.hasDerivAt_log hx.ne').mul_const (a-1)).const_add
    (log a)).deriv]
  ring

theorem uniformize {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    schwarzian (fun z => z^a) x = (1-a^2)/(2*x^2) := by
  have he : logDerivative (fun z => z^a) =ᶠ[𝓝 x] fun z => (a-1)/z := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact power_log ha hz
  have hd : HasDerivAt (fun z => (a-1)/z) ((0*x-(a-1)*1)/x^2) x :=
    (hasDerivAt_const x (a-1)).div (hasDerivAt_id' x) hx.ne'
  rw [schwarzian,he.deriv_eq,power_log ha hx,hd.deriv]
  field_simp
  ring

/-- H is the holomorphic weight of one twist operator in the replicated theory.
F is the logarithm of the plane two-point function at separation r. -/
structure Ward (c ε n H : ℝ) (F : ℝ → ℝ) : Prop where
  stress : ∀ z, 0 < z → H/z^2 = n*(c/12)*schwarzian (fun x => x^(1/n)) z
  smooth : ∀ r, 0 < r → DifferentiableAt ℝ F r
  dilation : ∀ r, 0 < r → r*deriv F r + 4*H = 0
  normalized : F ε = 0

namespace Ward
variable {c ε n H β ℓ : ℝ} {F : ℝ → ℝ}

theorem weight (w : Ward c ε n H F) (hn : 0 < n) :
    H = c/24*(n-1/n) := by
  have he := w.stress 1 one_pos
  rw [uniformize (by positivity) one_pos,one_pow,div_one] at he
  rw [he]
  field_simp
  ring

theorem plane (w : Ward c ε n H F) (he : 0 < ε) {r : ℝ} (hr : 0 < r) :
    F r = -4*H * log (r/ε) := by
  let G := fun t => F t + 4*H*log t
  have hd (t) (ht : 0 < t) : HasDerivAt G 0 t := by
    have h := (w.smooth t ht).hasDerivAt.add ((Real.hasDerivAt_log ht.ne').const_mul (4*H))
    have e : deriv F t + 4*H*t⁻¹ = 0 := by
      field_simp
      linarith [w.dilation t ht]
    rw [e] at h
    exact h
  have eg := isOpen_Ioi.is_const_of_deriv_eq_zero (f:=G) isPreconnected_Ioi
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hr he
  unfold G at eg
  rw [w.normalized] at eg
  rw [Real.log_div hr.ne' he.ne']
  linarith

/-- Plane distance and the two Jacobians for the centered endpoints
of an interval in exponential cylinder coordinates. -/
def cylinderLog (F : ℝ → ℝ) (H β ℓ : ℝ) :=
  let u := π*ℓ/β
  let p := 2*π/β
  F (exp u - exp (-u)) + 2*H * (log (p*exp u) + log (p*exp (-u)))

theorem cylinder (w : Ward c ε n H F) (he : 0 < ε) (hn : 0 < n)
    (hb : 0 < β) (hl : 0 < ℓ) : cylinderLog F H β ℓ = logMoment c β ℓ ε n := by
  have hu : 0 < π*ℓ/β := by positivity
  have hp : 0 < 2*π/β := by positivity
  have hr := sub_pos.mpr (exp_lt_exp.mpr (neg_lt_self hu))
  unfold cylinderLog
  dsimp only
  rw [w.plane he hr,log_mul hp.ne' (exp_pos _).ne',log_mul hp.ne' (exp_pos _).ne',
    log_exp,log_exp,w.weight hn,logMoment,← ThermalInterval.cylinder,
    log_div (div_pos hr hp).ne' he.ne',log_div hr.ne' hp.ne', log_div hr.ne' he.ne']
  ring
end Ward
end
end FromAxioms.TwistWeights
