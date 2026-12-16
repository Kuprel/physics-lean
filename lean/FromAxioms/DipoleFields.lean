import FromAxioms.Poynting

/-!
# Retarded electric dipole in polar coordinates

Take the polar axis along the dipole, with signed amplitude p. We
start at electric dipole order in the retarded potentials. The angular
component is the coefficient of dθ, hence r times the component in
the unit tangent frame. All inverse powers of r are kept when taking
derivatives. The azimuthal potential and all φ derivatives vanish.
-/
namespace FromAxioms.Dipole
noncomputable section
open MaxwellPotential MeasureTheory Set Filter Topology Real

def K (ε : ℝ) := (4 * π * ε)⁻¹
def moment (p ω t : ℝ) := p * cos (ω*t)
def speed (p ω t : ℝ) := p * (-sin (ω*t) * ω)
def accel (p ω t : ℝ) := -p * ω^2 * cos (ω*t)

theorem speed_deriv (p ω t : ℝ) : HasDerivAt (speed p ω) (accel p ω t) t := by
  have h := (hasDerivAt_id' t).const_mul ω
  convert ((h.sin.neg.mul_const ω).const_mul p) using 1 <;> try rfl
  simp [accel]
  ring

theorem moment_deriv (p ω t : ℝ) : HasDerivAt (moment p ω) (speed p ω t) t := by
  unfold moment
  simpa [speed] using ((hasDerivAt_id' t).const_mul ω).cos.const_mul p

def scalar (ε c p ω r t θ : ℝ) :=
  K ε * cos θ * (moment p ω (t-r/c) / r^2 + speed p ω (t-r/c) / (c*r))

def radialA (ε c p ω r t θ : ℝ) :=
  K ε * cos θ * (speed p ω (t-r/c) / (c^2*r))

def polarA (ε c p ω r t θ : ℝ) :=
  -K ε * sin θ * (speed p ω (t-r/c) / c^2)

/-- The tangential fields multiplied by r. In coordinates
r Eθ = −∂θ Φ − ∂t Aθ and r Bφ = ∂r Aθ − ∂θ Ar. -/
def rE (ε c p ω r t θ : ℝ) :=
  -deriv (scalar ε c p ω r t) θ - deriv (fun s => polarA ε c p ω r s θ) t

def rB (ε c p ω r t θ : ℝ) :=
  deriv (fun s => polarA ε c p ω s t θ) r - deriv (radialA ε c p ω r t) θ

def radiation (c p ω r u : ℝ) :=
  speed p ω u / (c*r) + accel p ω u / c^2

theorem electric (ε c p ω r t θ : ℝ) :
    rE ε c p ω r t θ = K ε * sin θ *
      (moment p ω (t-r/c) / r^2 + radiation c p ω r (t-r/c)) := by
  have hx := ((hasDerivAt_cos θ).const_mul (K ε)).mul_const
    (moment p ω (t-r/c) / r^2 + speed p ω (t-r/c) / (c*r))
  have ht := (((speed_deriv p ω (t-r/c)).comp t
    ((hasDerivAt_id' t).sub_const (r/c))).div_const (c^2)).const_mul (-K ε * sin θ)
  unfold rE scalar polarA radiation
  rw [hx.deriv]
  simp only [Function.comp_def] at ht
  rw [ht.deriv]
  ring

theorem magnetic (ε c p ω r t θ : ℝ) :
    rB ε c p ω r t θ = K ε * sin θ * radiation c p ω r (t-r/c) / c := by
  have hx := ((hasDerivAt_cos θ).const_mul (K ε)).mul_const (speed p ω (t-r/c) / (c^2*r))
  have hr := (((speed_deriv p ω (t-r/c)).comp r
    (((hasDerivAt_id' r).div_const c).const_sub t)).div_const (c^2)).const_mul (-K ε * sin θ)
  unfold rB polarA radialA radiation
  simp only [Function.comp_def] at hr
  rw [hx.deriv,hr.deriv]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


/-- In the oriented orthonormal frame (θ,φ,r), the radial component
of E × B is Eθ Bφ. Use μ⁻¹ = ε c². -/
def perAngle (ε c p ω r t θ : ℝ) :=
  ε * c^2 * rE ε c p ω r t θ * rB ε c p ω r t θ

def power (ε c p ω r t : ℝ) :=
  ∫ θ in (0:ℝ)..π, ∫ _φ in (0:ℝ)..(2*π), sin θ * perAngle ε c p ω r t θ

theorem angular : (∫ θ in (0:ℝ)..π, sin θ ^ 3) = 4/3 := by
  rw [integral_sin_pow 1]
  simp only [pow_one,integral_sin,sin_zero,sin_pi,cos_zero,cos_pi]
  norm_num

theorem power_at (p ω r u : ℝ) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    power ε c p ω r (u+r/c) =
      c / (6*π*ε) * ((moment p ω u / r^2 + radiation c p ω r u) * radiation c p ω r u) := by
  let k := ε * c * (K ε)^2 * ((moment p ω u / r^2 + radiation c p ω r u) * radiation c p ω r u)
  have h (θ : ℝ) : sin θ * perAngle ε c p ω r (u+r/c) θ = k * sin θ ^ 3 := by
    rw [perAngle,electric,magnetic,add_sub_cancel_right]
    dsimp only [k]
    field_simp
  unfold power
  simp_rw [h,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,angular]
  dsimp only [k,K]
  field_simp
  ring


def atInfinity (ε c p ω u : ℝ) :=
  p^2 * ω^4 / (6*π*ε*c^3) * cos (ω*u)^2

theorem split_power (p ω r u : ℝ) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    power ε c p ω r (u+r/c) = atInfinity ε c p ω u + c / (6*π*ε) *
      (moment p ω u * speed p ω u / c * r⁻¹^3 +
      (moment p ω u * accel p ω u + speed p ω u ^ 2) / c^2 * r⁻¹^2 +
      2 * speed p ω u * accel p ω u / c^3 * r⁻¹) := by
  rw [power_at p ω r u he hc]
  unfold radiation atInfinity accel
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  generalize r⁻¹ = z
  field_simp
  ring

/-- Hold retarded time u fixed to follow one outgoing wavefront. -/
theorem far_limit (p ω u : ℝ) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    Tendsto (fun r => power ε c p ω r (u+r/c)) atTop (𝓝 (atInfinity ε c p ω u)) := by
  simp_rw [fun r => split_power p ω r u he hc]
  have h : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl (a b d k q : ℝ) :
      Tendsto (fun r => q + k * (a * r⁻¹^3 + b * r⁻¹^2 + d * r⁻¹)) atTop (𝓝 q) := by
    simpa only [zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),mul_zero,
      add_zero] using (((((h.pow 3).const_mul a).add ((h.pow 2).const_mul b)).add
        (h.const_mul d)).const_mul k).const_add q
  exact hl _ _ _ _ _

def period (ω : ℝ) := 2*π / ω
def average (ω : ℝ) (f : ℝ → ℝ) := (∫ u in (0:ℝ)..period ω, f u) / period ω

theorem mean_far (ε c p : ℝ) {ω : ℝ} (hw : 0 < ω) :
    average ω (atInfinity ε c p ω) = ω^4 * |p|^2 / (12*π*ε*c^3) := by
  have h : ω * period ω = 2 * π := by unfold period; field_simp
  unfold average atInfinity
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
    (fun z => cos z^2) hw.ne',h,mul_zero,integral_cos_sq,sin_two_pi,sin_zero,smul_eq_mul,
    sq_abs]
  unfold period
  simp only [mul_zero,sub_zero,zero_add,div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  ring


/-- The finite-radius correction is the time derivative of a
periodic function, so even before taking the limit it averages to zero. -/
def stored (ε c p ω r u : ℝ) :=
  c / (6*π*ε) * (moment p ω u ^ 2 / (2*c) * r⁻¹^3 +
    moment p ω u * speed p ω u / c^2 * r⁻¹^2 + speed p ω u ^ 2 / c^3 * r⁻¹)

theorem exact_correction (p ω r u : ℝ) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    HasDerivAt (stored ε c p ω r)
      (power ε c p ω r (u+r/c) - atInfinity ε c p ω u) u := by
  have h := moment_deriv p ω u
  have g := speed_deriv p ω u
  have h₁ := (((h.pow 2).div_const (2*c)).mul_const (r⁻¹^3))
  have h₂ := (((h.mul g).div_const (c^2)).mul_const (r⁻¹^2))
  have h₃ := (((g.pow 2).div_const (c^3)).mul_const r⁻¹)
  convert ((h₁.add h₂).add h₃).const_mul (c / (6*π*ε)) using 1 <;> try rfl
  rw [split_power p ω r u he hc]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,div_eq_mul_inv,mul_inv_rev]
  ring

theorem mean_power (p : ℝ) {ε c ω r : ℝ} (he : 0 < ε) (hc : 0 < c)
    (hw : 0 < ω) (_hr : 0 < r) :
    average ω (fun u => power ε c p ω r (u+r/c)) =
      ω^4 * |p|^2 / (12*π*ε*c^3) := by
  have h : ω * period ω = 2 * π := by unfold period; field_simp
  have hz : stored ε c p ω r (period ω) = stored ε c p ω r 0 := by
    simp [stored,moment,speed,h]
  have ca : Continuous (atInfinity ε c p ω) := by unfold atInfinity; fun_prop
  have cb : Continuous (fun u => power ε c p ω r (u+r/c)) := by
    simp_rw [fun u => power_at p ω r u he hc]
    unfold moment radiation speed accel
    fun_prop
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := period ω) (fun u _ => exact_correction p ω r u he hc)
    ((cb.intervalIntegrable _ _).sub (ca.intervalIntegrable _ _))
  rw [intervalIntegral.integral_sub (cb.intervalIntegrable _ _) (ca.intervalIntegrable _ _),
    hz,sub_self,sub_eq_zero] at hd
  rw [← mean_far ε c p hw,average,average,hd]


end
end FromAxioms.Dipole
