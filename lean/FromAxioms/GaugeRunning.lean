import FromAxioms.MagneticTrace

/-!
# The one-loop gauge beta function

We use the background-field definition with the vector, ghost and Dirac
spectra in MagneticTrace. Extract the local quadratic term before doing
the proper-time integral. The scale μ is in units of a fixed reference
scale. The classical magnetic energy is B²/(2g²). The factor of two in
the inverse coupling shift therefore converts a coefficient of B² to
a coefficient of B²/2.

The remainder statement is perturbative, for any finite collection of
higher-loop two-point graphs. It does not require summability of an
infinite perturbation series.
-/
namespace FromAxioms.GaugeRunning
open Filter Topology Real MagneticTrace Asymptotics
noncomputable section
variable {N : ℕ} {q : Fin N → ℝ}

/-- Free four-dimensional proper-time density, from four Gaussian integrals. -/
def freeDensity (t : ℝ) :=
  ((∫ x : ℝ, exp (-t*x^2))/(2*π))^4

theorem density {t : ℝ} (ht : 0 < t) : freeDensity t * t^2 = 1/(16*π^2) := by
  rw [freeDensity,integral_gaussian,div_pow,show (√(π/t))^4 = ((√(π/t))^2)^2 by ring,
    sq_sqrt (by positivity)]
  field_simp
  ring

def shift (q : Fin N → ℝ) (f : ℕ) (μ : ℝ) :=
  ∫ t in (μ^2)⁻¹..1, 2 * freeDensity t * t^2 *
    limUnder (𝓝[>] 0) (response q f) / t

def coeff (N f : ℕ) := (11*(N:ℝ)-2*f)/(48*π^2)

theorem integration (h : Cartan q) (f : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    shift q f μ = 2 * coeff N f * log μ := by
  have nz : 0 ∉ Set.uIcc (μ^2)⁻¹ 1 := by
    have p : 0 < (μ^2)⁻¹ := by positivity
    exact fun t => (lt_min p zero_lt_one).not_ge t.1
  have e : shift q f μ = ∫ t in (μ^2)⁻¹..1, coeff N f * t⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have pos : 0 < t := (lt_min (by positivity : 0 < (μ^2)⁻¹) zero_lt_one).trans_le ht.1
    dsimp only
    rw [mul_assoc 2,density pos,(heat_limit q h f).limUnder_eq,coeff]
    ring
  rw [e,intervalIntegral.integral_const_mul,integral_inv nz,one_div,inv_inv,log_pow]
  push_cast
  ring

def scaleFactor (q : Fin N → ℝ) (f : ℕ) (g μ : ℝ) := 1 + g^2 * shift q f μ

def running (q : Fin N → ℝ) (f : ℕ) (g μ : ℝ) := g / √(scaleFactor q f g μ)

theorem reference (q : Fin N → ℝ) (f : ℕ) (g : ℝ) : scaleFactor q f g 1 = 1 := by
  simp [scaleFactor,shift]

theorem flow (h : Cartan q) (f : ℕ) (g : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (domain : 0 < scaleFactor q f g μ) :
    μ * deriv (running q f g) μ =
      -(11*(N:ℝ)-2*f) * (running q f g μ)^3 / (48*π^2) := by
  have ds : HasDerivAt (shift q f) (2*coeff N f * μ⁻¹) μ := by
    apply ((hasDerivAt_log hμ.ne').const_mul (2*coeff N f)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hμ] with y hy
    exact integration h f hy
  have dd := ((ds.const_mul (g^2)).const_add 1).sqrt domain.ne'
  have du : HasDerivAt (running q f g)
      (-(g * (g^2 * (2*coeff N f * μ⁻¹) / (2*√(scaleFactor q f g μ)))) /
       (√(scaleFactor q f g μ))^2) μ := by
    simpa only [zero_mul,zero_sub] using!
      ((hasDerivAt_const μ g).div dd (Real.sqrt_pos.mpr domain).ne')
  rw [du.deriv, running,coeff]
  have hp := Real.sqrt_pos.mpr domain
  field_simp

def beta (q : Fin N → ℝ) (f : ℕ) (g : ℝ) := deriv (running q f g) 1

theorem one_loop (h : Cartan q) (f : ℕ) (g : ℝ) :
    beta q f g = -(11*(N:ℝ)-2*f)*g^3/(48*π^2) := by
  simpa [beta,running,reference] using flow h f g zero_lt_one (by rw [reference]; norm_num)

def asymptoticallyFree (q : Fin N → ℝ) (f : ℕ) (g : ℝ) :=
  (∀ᶠ μ in atTop, 0 < scaleFactor q f g μ) ∧ Tendsto (running q f g) atTop (𝓝 0)

theorem freedom (h : Cartan q) (f : ℕ) {g : ℝ} (hg : 0 < g) :
    asymptoticallyFree q f g ↔ (f:ℝ) < 11*N/2 := by
  have sign : 0 < coeff N f ↔ (f:ℝ) < 11*N/2 := by
    unfold coeff
    rw [lt_div_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  rw [← sign]
  constructor
  · rintro ⟨pos,lim⟩
    by_contra! bad
    obtain ⟨μ,hm,hd,hl⟩ := ((eventually_gt_atTop (1:ℝ)).and
      (pos.and (lim.eventually (gt_mem_nhds hg)))).exists
    have upper : scaleFactor q f g μ ≤ 1 := by
      rw [scaleFactor,integration h f (by linarith)]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad)
          (log_nonneg hm.le)))
    have le : √(scaleFactor q f g μ) ≤ 1 := (sqrt_le_sqrt upper).trans_eq sqrt_one
    exact hl.not_ge ((le_div_iff₀ (sqrt_pos.mpr hd)).mpr
      (by simpa using mul_le_mul_of_nonneg_left le hg.le))
  · intro pos
    have inf : Tendsto (scaleFactor q f g) atTop atTop := by
      apply tendsto_atTop_mono' atTop _ ((tendsto_log_atTop.const_mul_atTop
        (show 0 < 2*coeff N f by positivity)).const_mul_atTop (show 0 < g^2 by positivity))
      filter_upwards [eventually_gt_atTop (0:ℝ)] with μ hμ
      rw [scaleFactor,integration h f hμ]
      linarith
    exact ⟨inf.eventually (eventually_gt_atTop 0),
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp inf)⟩

theorem qcd {q : Fin 3 → ℝ} (h : Cartan q) (f : ℕ) {g : ℝ} (hg : 0 < g) :
    asymptoticallyFree q f g ↔ f ≤ 16 := by
  rw [freedom h f hg,lt_div_iff₀ (by norm_num)]
  norm_cast
  omega

/-- Coupling degree from the incidences of a connected two-point graph.
Ghost and fermion interactions with one gauge boson count as trivalent.
The loop count is internal edges minus vertices plus one. -/
structure HigherGraph where
  cubic : ℕ
  quartic : ℕ
  internal : ℕ
  loops : ℕ
  incidence : 3*cubic + 4*quartic = 2*internal + 2
  connected : loops + cubic + quartic = internal + 1
  higher : 2 ≤ loops
  amplitude : ℝ

theorem degree (Γ : HigherGraph) :
    Γ.cubic + 2*Γ.quartic = 2*Γ.loops ∧ 4 ≤ Γ.cubic + 2*Γ.quartic := by
  have := Γ.incidence
  have := Γ.connected
  have := Γ.higher
  omega

/-- The two-point renormalization multiplies g once in the beta function. -/
def truncation {J : Type} [Fintype J] (q : Fin N → ℝ) (f : ℕ) (graphs : J → HigherGraph) (g : ℝ) :=
  beta q f g + g * ∑ j, (graphs j).amplitude * g^((graphs j).cubic + 2*(graphs j).quartic)

theorem perturbative {J : Type} [Fintype J] (h : Cartan q) (f : ℕ) (graphs : J → HigherGraph) :
    (fun g => truncation q f graphs g - (-(11*(N:ℝ)-2*f)*g^3/(48*π^2))) =O[𝓝 0]
      (fun g : ℝ => g^5) := by
  let t := fun g : ℝ => ∑ j, (graphs j).amplitude *
    g^((graphs j).cubic + 2*(graphs j).quartic - 4)
  have c : Continuous t := by unfold t; fun_prop
  have b := (c.continuousAt (x := 0)).isBigO (F := ℝ)
  have e : (fun g => truncation q f graphs g - (-(11*(N:ℝ)-2*f)*g^3/(48*π^2))) =
      (fun g : ℝ => t g * g^5) := by
    funext g
    rw [truncation,one_loop h,add_sub_cancel_left,Finset.mul_sum]
    unfold t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have k := (degree (graphs j)).2
    rw [mul_assoc,← pow_add,show (graphs j).cubic + 2*(graphs j).quartic - 4 + 5 =
      (graphs j).cubic + 2*(graphs j).quartic + 1 by omega,pow_succ]
    ring
  rw [e]
  simpa using b.mul (isBigO_refl (fun g : ℝ => g^5) (𝓝 0))

/-- An explicit Cartan direction exists in every SU(N), N ≥ 2. -/
theorem exists_direction (hn : 2 ≤ N) : ∃ q : Fin N → ℝ, Cartan q := by
  let a : Fin N := ⟨0,by omega⟩
  let b : Fin N := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  let q := fun i => (if a = i then (1:ℝ)/2 else 0) - (if b = i then 1/2 else 0)
  have sq (i) : q i ^ 2 =
      (if a = i then (1:ℝ)/4 else 0) + (if b = i then (1:ℝ)/4 else 0) := by
    unfold q
    split_ifs <;> norm_num
    grind
  exact ⟨q,by constructor
              · simp [q,Finset.sum_sub_distrib]
              · norm_num [sq,Finset.sum_add_distrib]⟩

theorem su (hn : 2 ≤ N) (f : ℕ) :
    ∃ q : Fin N → ℝ, Cartan q ∧
      (∀ g, beta q f g = -(11*(N:ℝ)-2*f)*g^3/(48*π^2)) ∧
      (∀ g : ℝ, 0 < g → (asymptoticallyFree q f g ↔ (f:ℝ) < 11*N/2)) := by
  obtain ⟨v,hv⟩ := exists_direction hn
  exact ⟨v,hv,one_loop hv f,fun _ hg => freedom hv f hg⟩

end
end FromAxioms.GaugeRunning
