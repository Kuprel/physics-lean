import FromAxioms.MetricVertex

/-!
# Soft residues beyond a fixed scalar action

The inverse propagator may be any differentiable function of momentum
squared with a simple zero at the external momentum. The insertion may
have any additional continuous transverse terms. The local Ward identity
forces its value at zero transfer. Dividing by the pole removes the
derivative of the inverse propagator, for both spin one and spin two.
-/
namespace FromAxioms.WardResidue
noncomputable section
open Forces QEDScattering Filter Topology

abbrev Current := Four → Four →ₗ[ℝ] ℝ
abbrev Stress := Four → LinearMap.BilinForm ℝ Four

def line (F : ℝ → ℝ) (p k : Four) := F (minkowski (p+k) (p+k))

structure Simple (F : ℝ → ℝ) (p : Four) (Z : ℝ) : Prop where
  shell : F (minkowski p p) = 0
  slope : HasDerivAt F Z (minkowski p p)
  simple : Z ≠ 0

/-- Only the contracted insertion is fixed, locally around zero
transfer, with the incoming hard momentum on shell. -/
structure Ward (F : ℝ → ℝ) (p : Four) (g : ℝ) (J : Current) : Prop where
  regular : ∀ a, ContinuousAt (fun k => J k a) 0
  longitudinal : ∀ᶠ k in 𝓝 (0 : Four), J k k = g * line F p k

variable {F : ℝ → ℝ} {p q : Four} {Z g : ℝ} {J : Current}

theorem approach (a : Four) :
    Tendsto (fun t : ℝ => t • a) (𝓝[≠] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => t • a) := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

theorem slope (h : Simple F p Z) (a : Four) :
    Tendsto (fun t : ℝ => line F p (t • a) / t) (𝓝[≠] 0)
      (𝓝 (Z * (2 * minkowski p a))) := by
  have hd : HasDerivAt (fun t : ℝ => minkowski (p + t • a) (p + t • a))
      (2 * minkowski p a) 0 := by
    have he (t : ℝ) : minkowski (p + t • a) (p + t • a) =
        minkowski p p + t * (2 * minkowski p a) + t^2 * minkowski a a := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, minkowski_symm a p]
      ring
    rw [funext he]
    simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const
      (2 * minkowski p a)).const_add (minkowski p p)).add
        (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (minkowski a a)))
  have hf := (h.slope.comp_of_eq 0 hd (by simp)).tendsto_slope_zero
  simpa only [Function.comp_apply, zero_add, zero_smul, add_zero, h.shell, sub_zero,
    smul_eq_mul, inv_mul_eq_div, line] using hf

theorem fixed (h : Simple F p Z) (w : Ward F p g J) (a : Four) :
    J 0 a = g * (Z * (2 * minkowski p a)) := by
  apply tendsto_nhds_unique ((w.regular a).tendsto.comp (approach a))
  apply ((slope h a).const_mul g).congr'
  filter_upwards [(approach a).eventually w.longitudinal, self_mem_nhdsWithin] with t hw ht
  change t ≠ 0 at ht
  rw [map_smul, smul_eq_mul] at hw
  change g * (line F p (t • a) / t) = J (t • a) a
  rw [← mul_div_assoc, ← hw, mul_div_cancel_left₀ _ ht]

theorem off_shell (h : Simple F p Z) (hq : minkowski p q ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), line F p (t • q) ≠ 0 := by
  have hn := mul_ne_zero h.simple (mul_ne_zero two_ne_zero hq)
  exact ((slope h q).eventually_ne hn).mono fun _ ht => left_ne_zero_of_mul (by
    rw [← div_eq_mul_inv]; exact ht)


/-- The pole coefficient does not depend on the normalization Z. Both
incoming and outgoing lines are covered by choosing q or −q. -/
theorem photon (h : Simple F p Z) (w : Ward F p g J) (a : Four) (hq : minkowski p q ≠ 0) :
    Tendsto (fun t : ℝ => t * (J (t • q) a / line F p (t • q)))
      (𝓝[≠] 0) (𝓝 (g * (minkowski p a / minkowski p q))) := by
  have hn := mul_ne_zero h.simple (mul_ne_zero two_ne_zero hq)
  have hlim := ((w.regular a).tendsto.comp (approach q)).div (slope h q) hn
  have he : J 0 a / (Z * (2 * minkowski p q)) = g * (minkowski p a / minkowski p q) := by
    rw [fixed h w, mul_div_assoc, mul_div_mul_left _ _ h.simple, mul_div_mul_left _ _ two_ne_zero]
  rw [← he]
  apply hlim.congr'
  filter_upwards with t
  change J (t • q) a / (line F p (t • q) / t) = _
  rw [div_div_eq_mul_div, mul_comm _ t, mul_div_assoc]

structure WardTwo (F : ℝ → ℝ) (p : Four) (g : ℝ) (T : Stress) : Prop where
  regular : ∀ a b, ContinuousAt (fun k => T k a b) 0
  longitudinal : ∀ b, ∀ᶠ k in 𝓝 (0 : Four),
    T k k b = g * line F p k * minkowski p b

theorem graviton {T : Stress} (h : Simple F p Z) (w : WardTwo F p g T)
    (a b : Four) (hq : minkowski p q ≠ 0) :
    Tendsto (fun t : ℝ => t * (T (t • q) a b / line F p (t • q)))
      (𝓝[≠] 0) (𝓝 (g * (minkowski p a * minkowski p b / minkowski p q))) := by
  have hw : Ward F p (g * minkowski p b) (fun k => (T k).flip b) := by
    refine ⟨fun x => w.regular x b, ?_⟩
    filter_upwards [w.longitudinal b] with k hk
    change T k k b = _
    rw [hk]
    ring
  rw [show g * (minkowski p a * minkowski p b / minkowski p q) =
      g * minkowski p b * (minkowski p a / minkowski p q) by ring]
  exact photon h hw a hq


/-- The scalar action and its stress including the trace term. -/
def free (m : ℝ) (s : ℝ) := s + m^2

def electric (p : Four) (g : ℝ) : Current :=
  fun k => g • minkowski (p + (p+k))

def stress (p : Four) (g m : ℝ) : Stress := fun k =>
  LinearMap.mk₂ ℝ (fun a b => g * (minkowski p a * minkowski (p+k) b +
      minkowski p b * minkowski (p+k) a - minkowski a b * (minkowski p (p+k) + m^2)))
    (by intros; simp only [map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul, smul_eq_mul]; ring)

variable {m : ℝ}

theorem free_simple (hp : minkowski p p = -m^2) : Simple (free m) p 1 :=
  ⟨by simp [free, hp], (hasDerivAt_id' _).add_const _, one_ne_zero⟩

theorem electric_eq (p k a : Four) (g m : ℝ) :
    electric p g k a = deriv (TreeResponse.coupled minkowski g m p (p+k) a) 0 := by
  rw [(TreeResponse.minimal_scalar _ minkowski_symm _ _ _ _ _).deriv]
  rfl

theorem electric_ward (hp : minkowski p p = -m^2) (g : ℝ) :
    Ward (free m) p g (electric p g) := by
  constructor
  · intro a
    simp only [electric, LinearMap.smul_apply, smul_eq_mul, minkowski_apply, Pi.add_apply]
    fun_prop
  · filter_upwards with k
    simp only [electric, LinearMap.smul_apply, smul_eq_mul, line, free, map_add,
      LinearMap.add_apply, minkowski_symm k p, hp]
    ring

theorem stress_ward (hp : minkowski p p = -m^2) (g : ℝ) :
    WardTwo (free m) p g (stress p g m) := by
  constructor
  · intro a b
    simp only [stress, LinearMap.mk₂_apply, minkowski_apply, Pi.add_apply]
    fun_prop
  · intro b
    filter_upwards with k
    simp only [stress, LinearMap.mk₂_apply, line, free, map_add, LinearMap.add_apply,
      minkowski_symm k p, hp]
    ring


/-- A symmetric metric probe. Its trace need not vanish. -/
def probe (a b : Four) : MetricVertex.Polarization :=
  LinearMap.mk₂ ℝ (fun x y => (minkowski x a * minkowski y b +
      minkowski x b * minkowski y a) / 2)
    (by intros; simp only [map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

theorem trace (a b : Four) : Soft.metricTrace (probe a b) = minkowski a b := by
  simp [Soft.metricTrace, probe, Fin.sum_univ_four, eta, sgn, Pi.single_apply, minkowski_apply]
  ring

/-- The term needed for the gravitational Ward identity comes from
the determinant of the metric, before imposing any gauge on the probe. -/
theorem stress_eq (p k a b : Four) (g m : ℝ) :
    stress p g m k a b =
      deriv (TreeResponse.inMetric minkowski (probe a b)
        (MetricVertex.density g (probe a b)) g m p (p+k)) 0 := by
  have hd := (MetricVertex.volume_rate g (probe a b)).mul
    (((((hasDerivAt_id' (0 : ℝ)).const_mul (2*g)).mul_const
      (probe a b p (p+k))).const_add (minkowski p (p+k))).add_const (m^2))
  have he : HasDerivAt (TreeResponse.inMetric minkowski (probe a b)
      (MetricVertex.density g (probe a b)) g m p (p+k)) (stress p g m k a b) 0 := by
    convert hd using 1 <;> try rfl
    rw [trace, show MetricVertex.density g (probe a b) 0 = 1 by simp [MetricVertex.density]]
    simp only [stress, probe, LinearMap.mk₂_apply]
    ring
  exact he.deriv.symm

end
end FromAxioms.WardResidue
