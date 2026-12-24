import math.BoundaryReadings

/-!
# Corotating regularity and the BTZ thermal reference

Choose a radius whose radial metric coefficient tends to one. In
these units, smooth closure of the thermal circle means that the
ratio of circumference to radius tends to 2π. The entropy is the
thermodynamic limit of the boundary log count per unit scale. No
entropy formula or first law is an input to the count.
-/
namespace Theory.BTZReadings
noncomputable section
open Real BTZ Filter Topology Holography BoundaryReadings BTZCount
variable {L G p q T : ℝ}

/-- The distance coordinate is positive just outside the outer root. -/
def radius (L p q x : ℝ) := √(p^2 + ((p^2 - q^2)/L^2)*x^2)
def radial (L G p q x : ℝ) :=
  (deriv (radius L p q) x)^2 / lapse L G (mass L G p q) (spin L G p q) (radius L p q x)

def timeSq (L G p q x : ℝ) :=
  -normSq L G (mass L G p q) (spin L G p q) (radius L p q x)
    ![1,0,angularVelocity L p q]

theorem gap (hq : |q| < p) : 0 < p^2 - q^2 := by
  rw [← sq_abs q]
  exact sub_pos.mpr (pow_lt_pow_left₀ hq (abs_nonneg _) (by decide))

theorem chart (hL : 0 < L) (hq : |q| < p) (x : ℝ) :
    0 < radius L p q x ∧
    (radius L p q x)^2 = p^2 + ((p^2-q^2)/L^2)*x^2 ∧
    deriv (radius L p q) x = ((p^2-q^2)/L^2)*x / radius L p q x := by
  have hp := (abs_nonneg _).trans_lt hq
  have g := gap hq
  have h : 0 < p^2 + ((p^2-q^2)/L^2)*x^2 := by positivity
  refine ⟨Real.sqrt_pos.mpr h,Real.sq_sqrt h.le,?_⟩
  have dh := (((hasDerivAt_id' x).pow 2).const_mul ((p^2-q^2)/L^2)).const_add (p^2)
  simp only [Pi.pow_apply] at dh
  apply HasDerivAt.deriv
  apply (dh.sqrt h.ne').congr_deriv
  unfold radius
  ring

theorem radial_limit (hL : 0 < L) (hG : 0 < G) (hq : |q| < p) :
    Tendsto (radial L G p q) (𝓝[>] 0) (𝓝 1) := by
  have cont : ContinuousAt (fun x : ℝ => L^2 / (L^2 + x^2)) 0 := by
    fun_prop (disch := positivity)
  have lim : Tendsto (fun x : ℝ => L^2 / (L^2 + x^2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [hL.ne'] using cont.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have x0 : 0 < x := hx
  have g := gap hq
  obtain ⟨r,e,v⟩ := chart hL hq x
  have a : (radius L p q x)^2 - p^2 = (p^2-q^2)*x^2/L^2 := by rw [e]; ring
  have b : (radius L p q x)^2 - q^2 = (p^2-q^2)*(L^2+x^2)/L^2 := by
    rw [e]
    field_simp
    ring
  rw [radial,v,lapse_factors hL.ne' hG.ne' r.ne',a,b]
  field_simp

theorem time_norm (hL : 0 < L) (hG : 0 < G) (hq : |q| < p) (x : ℝ) :
    timeSq L G p q x = (surfaceGravity L p q * x)^2 := by
  have hp := (abs_nonneg _).trans_lt hq
  have e := (chart hL hq x).2.1
  simp [timeSq,normSq,metric,dotProduct,Matrix.mulVec,Fin.sum_univ_three,mass,spin,
    angularVelocity,surfaceGravity,e]
  field_simp
  ring

def regular (L G p q T : ℝ) : Prop :=
  0 < T ∧ Tendsto (radial L G p q) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x => (√(timeSq L G p q x) / T) / x) (𝓝[>] 0) (𝓝 (2*π))

theorem regular_iff (hL : 0 < L) (hG : 0 < G) (hq : |q| < p) (T : ℝ) :
    regular L G p q T ↔ T = temperature L p q := by
  have hp := (abs_nonneg _).trans_lt hq
  have g := gap hq
  have pos : 0 < surfaceGravity L p q := div_pos g (by positivity)
  have lim : Tendsto (fun x => (√(timeSq L G p q x) / T) / x)
      (𝓝[>] 0) (𝓝 (surfaceGravity L p q / T)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have x0 : 0 < x := hx
    rw [time_norm hL hG hq,Real.sqrt_sq (mul_pos pos x0).le,div_right_comm,
      mul_div_cancel_right₀ _ x0.ne']
  constructor
  · rintro ⟨ht,_,ratio⟩
    have eq := (div_eq_iff ht.ne').mp (tendsto_nhds_unique lim ratio)
    rw [temperature,eq,mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]
  · rintro rfl
    refine ⟨div_pos pos (by positivity),radial_limit hL hG hq,?_⟩
    rwa [temperature,div_div_cancel₀ pos.ne'] at lim

/- A modular spectrum at the geometric central charge suffices for
the large-window counts and all of their scaling consequences. -/
section Counting
variable {ι : Type*} (S : ModularSpectrum.Spectrum ι (brownHenneaux L G))

def density (p q n : ℝ) :=
  log (states S (n*p) (n*q) : ℝ) / n

theorem count_limit (hL : 0 < L) (hG : 0 < G) (hq : |q| < p) :
    Tendsto (density S p q) atTop (𝓝 (entropy G p)) := by
  have hp := (abs_nonneg _).trans_lt hq
  obtain ⟨l,r⟩ := abs_lt.mp hq
  have grow {x : ℝ} (hx : 0 < x) :
      Tendsto (fun n : ℝ => (n*x)^2/(16 * G * L)) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (tendsto_id.atTop_mul_const hx)).atTop_div_const (by positivity)
  have eq : ∀ᶠ n : ℝ in atTop, |n*q| ≤ n*p := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    rw [abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left hq.le hn.le
  have pluslim : Tendsto (fun n : ℝ => plus L G (n*p) (n*q)) atTop atTop := by
    apply (grow (show 0 < p+q by linarith)).congr'
    exact Eventually.of_forall fun n => by dsimp only; rw [plus,(chiral_energies hL hG _ _).1,mul_add]
  have minuslim : Tendsto (fun n : ℝ => minus L G (n*p) (n*q)) atTop atTop := by
    apply (grow (show 0 < p-q by linarith)).congr'
    exact Eventually.of_forall fun n => by dsimp only; rw [minus,(chiral_energies hL hG _ _).2,mul_sub]
  have asym := BTZCount.asymptotic S hL hG eq pluslim minuslim
  have lim := asym.mul_const (entropy G p)
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  dsimp [density,entropy]
  field_simp

/-- Entropy at scale t is the large-system log count per unit scale.
At t = 0 we measure the same window for every n. -/
def counted (p q t : ℝ) := limUnder atTop (density S (t*p) (t*q))

theorem scaled (hL : 0 < L) (hG : 0 < G) (hq : |q| < p) {t : ℝ} (ht : 0 ≤ t) :
    counted S p q t = entropy G (t*p) := by
  suffices h : Tendsto (density S (t*p) (t*q)) atTop (𝓝 (entropy G (t*p))) from
    h.limUnder_eq
  rcases ht.eq_or_lt with e|ht
  · subst t
    have h : Tendsto (fun n : ℝ => log (states S 0 0 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    unfold density
    simpa only [zero_mul,mul_zero,entropy,zero_div] using h
  · apply count_limit S hL hG
    rw [abs_mul,abs_of_pos ht]
    exact mul_lt_mul_of_pos_left hq ht

theorem variation (hL : 0 < L) (hG : 0 < G) (hq : |q| < p) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (counted S p q) t ∧
    deriv (fun x => mass L G (x*p) (x*q)) t =
      temperature L (t*p) (t*q) * deriv (counted S p q) t +
      angularVelocity L (t*p) (t*q) * deriv (fun x => spin L G (x*p) (x*q)) t := by
  have eq : counted S p q =ᶠ[𝓝 t] fun x => entropy G (x*p) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact scaled S hL hG hq (le_of_lt hx)
  constructor
  · apply DifferentiableAt.congr_of_eventuallyEq _ eq
    unfold entropy
    fun_prop
  · rw [eq.deriv_eq]
    exact BTZ.first_law hL hG (fun x => x*p) (fun x => x*q) t _ _
      ((hasDerivAt_id' t).mul_const p) ((hasDerivAt_id' t).mul_const q)
      (mul_pos ht ((abs_nonneg _).trans_lt hq))

/-- The regular circle fixes one positive temperature. The entropy of the
boundary measurement obeys the first law at every positive scale and tends
to 0 with the scale. At scale 0 the count does not grow, so its logarithm per unit scale tends to 0. -/
theorem btz_thermal_reference (hL : 0 < L) (hG : 0 < G) (hq : |q| < p) :
    (∃! T, regular L G p q T) ∧
    (∀ T, regular L G p q T → surfaceGravity L p q = 2 * π * T) ∧
    counted S p q 0 = 0 ∧ ContinuousOn (counted S p q) (Set.Ici 0) ∧
    (∀ t : ℝ, 0 < t → DifferentiableAt ℝ (counted S p q) t ∧
      deriv (fun x => mass L G (x*p) (x*q)) t =
        temperature L (t*p) (t*q) * deriv (counted S p q) t +
        angularVelocity L (t*p) (t*q) * deriv (fun x => spin L G (x*p) (x*q)) t) := by
  refine ⟨⟨_, (regular_iff hL hG hq _).mpr rfl, fun T => (regular_iff hL hG hq T).mp⟩,
    ?_, ?_, ?_, fun _ ht => variation S hL hG hq ht⟩
  · intro T h
    rw [(regular_iff hL hG hq T).mp h,temperature,mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  · simp [scaled S hL hG hq (le_refl 0),entropy]
  · have hc : Continuous (fun x : ℝ => entropy G (x*p)) := by unfold entropy; fun_prop
    exact hc.continuousOn.congr (fun _ hx => scaled S hL hG hq hx)

/-- Compare the two saddles using the measured log count. -/
theorem page (hL : 0 < L) (hG : 0 < G) (hT : 0 < T) :
    regular L G (equilibrium L T) 0 T ∧
    let F := mass L G (equilibrium L T) 0 - T * counted S (equilibrium L T) 0 1
    (thermalAdS G < F ↔ T < critical L) ∧
    (F = thermalAdS G ↔ T = critical L) ∧
    (F < thermalAdS G ↔ critical L < T) := by
  have hq : |(0:ℝ)| < equilibrium L T := by rw [abs_zero,equilibrium]; positivity
  refine ⟨(regular_iff hL hG hq _).mpr (equilibrium_temperature hL hT).symm,?_⟩
  rw [scaled S hL hG hq zero_le_one,one_mul]
  exact hawking_page hL hG hT.le
end Counting
end
end Theory.BTZReadings
