import FromAxioms.ObserverSpectrum

/-!
# Reconstructing a component spectrum from scalar window readings

The measured quantity is linear in a compact momentum window. Test the
first derivative in rapidity only at zero. Composition of the coordinate
changes propagates this one test along the whole orbit of each window.
-/
namespace FromAxioms.WindowBoost
open MeasureTheory Filter Topology LorentzSpectrum SpectralBoost ObserverSpectrum
noncomputable section

abbrev Window := CompactlySupportedContinuousMap Four ℝ
abbrev Readings := Window →ₚ[ℝ] ℝ

def move (t : ℝ) (g : Window) : Window :=
  ⟨⟨g ∘ change (Real.exp t), g.continuous.comp (frame _ (Real.exp_pos t)).continuous⟩,
    g.hasCompactSupport.comp_homeomorph (frame _ (Real.exp_pos t))⟩

theorem rest (g : Window) : move 0 g = g := by
  ext p
  simp [move, change, boost]

theorem compose (t u : ℝ) (g : Window) : move u (move t g) = move (t+u) g := by
  ext p
  change g (change (Real.exp t) (change (Real.exp u) p)) = g (change (Real.exp (t+u)) p)
  simp [change,boost,Real.exp_add,mul_assoc,mul_left_comm]

def generator (R : Readings) (a b : ℕ) :=
  ∀ g : Window, HasDerivAt (fun t => R (move t g)) (((a:ℝ)-b) * R g) 0

variable (R : Readings) {a b : ℕ}

theorem propagate (h : generator R a b) (g : Window) (t : ℝ) :
    HasDerivAt (fun u => R (move u g)) (((a:ℝ)-b) * R (move t g)) t := by
  have h₀ := h (move t g)
  rw [← sub_self t] at h₀
  simpa only [compose,add_sub_cancel] using h₀.comp_sub_const t t

theorem scale (h : generator R a b) (g : Window) (t : ℝ) :
    R (move t g) = Real.exp (((a:ℝ)-b)*t) * R g := by
  let k := (a:ℝ)-b
  let v := fun u => Real.exp (-k*u) * R (move u g)
  have hd (u : ℝ) : HasDerivAt v 0 u := by
    have he := (((hasDerivAt_id' u).const_mul (-k)).exp).mul (propagate R h g u)
    change HasDerivAt v (_ + _) u at he
    convert he using 1
    unfold k
    ring
  have eq := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simp only [v,neg_mul,Real.exp_neg,mul_zero,Real.exp_zero,inv_one,one_mul,rest] at eq
  exact (inv_mul_eq_iff_eq_mul₀ (Real.exp_pos _).ne').mp eq

def spectrum : Measure Four := RealRMK.rieszMeasure R

instance finite : IsFiniteMeasureOnCompacts (spectrum R) := by unfold spectrum; infer_instance

theorem read (g : Window) : ∫ p, g p ∂spectrum R = R g := RealRMK.integral_rieszMeasure R g

theorem integrate (h : generator R a b) {x : ℝ} (hx : 0 < x) (g : Window) :
    (∫ p, g (change x p) ∂spectrum R) = (x^a/x^b) * ∫ p, g p ∂spectrum R := by
  have e := scale R h g (Real.log x)
  rw [sub_mul,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hx,
    ← read,← read] at e
  simpa only [move,CompactlySupportedContinuousMap.coe_mk,ContinuousMap.coe_mk,
    Function.comp_apply,Real.exp_log hx] using e

theorem covariance (h : generator R a b) (x : ℝ) (hx : 0 < x) :
    Measure.map (change x) (spectrum R) = ENNReal.ofReal (x^a/x^b) • spectrum R := by
  have : (Measure.map (change x) (spectrum R)).Regular :=
    Measure.Regular.map (μ := spectrum R) (frame x hx)
  have : (ENNReal.ofReal (x^a/x^b) • spectrum R).Regular :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro g
  let f : Window := ⟨⟨fun p => (g p : ℝ), by fun_prop⟩,g.hasCompactSupport.comp_left (g := fun r : NNReal => (r : ℝ)) rfl⟩
  have hc : Continuous (change x) := (frame x hx).continuous
  rw [integral_map hc.measurable.aemeasurable (by fun_prop),integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  exact integrate R h hx f

/-- No counts in any nonnegative window confined to negative energy. -/
def dark (c v y z : ℝ) (g : Window) :=
  0 ≤ g ∧ ∀ p, g p ≠ 0 → observed c v y z p < 0

def lower := ∀ c v y z, 0 < c → v^2 + y^2 + z^2 < c^2 →
    ∀ g, dark c v y z g → R g = 0

theorem floor (h : lower R) : floorTest (spectrum R) := by
  intro c v y z hc hv K hK
  apply setIntegral_nonneg_ae hK.measurableSet
  filter_upwards [Measure.support_mem_ae (μ := spectrum R)] with p hp _
  by_contra! hn
  have ho : Continuous (observed c v y z) := by unfold observed energy; fun_prop
  obtain ⟨g,he,hk,hs,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := p)) (isOpen_lt ho continuous_const)
    (Set.singleton_subset_iff.mpr hn)
  let w : Window := ⟨g,hk⟩
  have eq := h c v y z hc hv w ⟨fun x => (hb x).1,
    fun x hx => hs (subset_tsupport g hx)⟩
  have pos : 0 < ∫ q, w q ∂spectrum R := by
    rw [integral_pos_iff_support_of_nonneg (f := ⇑w) (fun x => (hb x).1)
      (w.continuous.integrable_of_hasCompactSupport w.hasCompactSupport)]
    apply (Measure.mem_support_iff_forall p).mp hp
    exact w.continuous.continuousAt.eventually_ne (show w p ≠ 0 by
      change g p ≠ 0
      rw [he (Set.mem_singleton p)]
      exact one_ne_zero)
  rw [read,eq] at pos
  exact lt_irrefl _ pos

def growth := ∃ d : ℕ, Integrable (fun p => ((1 + energy p.1)^d)⁻¹) (spectrum R)

def power (f : Four → ℝ) := ∫ p, (f p)^2 ∂spectrum R

theorem power_nonneg (f : Four → ℝ) : 0 ≤ power R f :=
  integral_nonneg fun _ => sq_nonneg _

theorem intensity (h : generator R a b) {x : ℝ} (hx : 0 < x)
    (f : Four → ℝ) (hc : Continuous f) (hk : HasCompactSupport f) :
    power R (f ∘ change x) = (x^a / x^b) * power R f := by
  let w : Window := ⟨⟨fun p => (f p)^2, hc.pow 2⟩,
    hk.comp_left (g := fun r : ℝ => r^2) (by simp)⟩
  exact integrate R h hx w

/-- A scalar representative of the packet norm suffices for the
two-point argument. It carries no information about packet phases. -/
def packets (h : generator R a b) (lo : lower R) (hg : growth R) : Packets ℝ a b where
  μ := spectrum R
  floor := floor R lo
  tempered := hg
  state f := Real.sqrt (power R f)
  intensity f _ _ := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (power_nonneg R f)]
    rfl
  act _ := LinearIsometry.id
  transform x hx f hc hk := by
    rw [intensity R h hx f hc hk,Real.sqrt_mul (by positivity)]
    rfl

end
end FromAxioms.WindowBoost
