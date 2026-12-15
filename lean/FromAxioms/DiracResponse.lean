import FromAxioms.CovariantTree

/-!
# Compton response from the linearized Dirac equation

Vary the actual coupling to a superposition of two waves. Require only
a differentiable family solving the equation to first order at zero.
The outgoing source at second order is then fixed, independently of any
choice of homogeneous solution and without a series ansatz. We also
construct such a family and compute the on-shell limit of the residual.
-/

namespace FromAxioms.DiracResponse
noncomputable section
open Matrix QEDScattering FourierDirac ComptonResponse
open Complex (I)
open Filter Topology

def drive (k k' a b : Four) := background k a + background (-k') b

def interaction (m : ℝ) (k k' a b : Four) :=
  perturb m k a + perturb m (-k') b

theorem superpose (m e : ℝ) (P Q : Fin 4 → A) (ψ : SpinField) :
    residual m e (P + Q) ψ =
      residual m e P ψ + residual m e Q ψ - residual m e 0 ψ := by
  have hd (μ : Fin 4) :
      QEDGauge.D partialD (embed (I * e)) (P + Q) μ ψ =
        QEDGauge.D partialD (embed (I * e)) P μ ψ +
        QEDGauge.D partialD (embed (I * e)) Q μ ψ -
        QEDGauge.D partialD (embed (I * e)) 0 μ ψ := by
    funext i
    simp only [QEDGauge.D, QEDGauge.cov, Pi.add_apply, Pi.zero_apply, Pi.sub_apply]
    ring
  simp only [FourierDirac.residual, QEDGauge.dirac, hd, mulVec_sub, mulVec_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  abel

theorem free_residual (m e : ℝ) (ψ : SpinField) (r : Four) :
    coefficients (residual m e 0 ψ) r = I • (dirac m r *ᵥ coefficients ψ r) := by
  have he := equation m e 0 0 ψ r
  have h₀ : background 0 0 = 0 := by funext i; simp [background]
  have hz : perturb m 0 0 (spectrum ψ) r = 0 := by
    change DiracModes.insertion m (r - 0) 0 *ᵥ _ = _
    rw [DiracModes.insertion, sub_zero, sub_zero, sub_self, Matrix.zero_mulVec]
  rw [h₀, hz, smul_zero, sub_zero] at he
  exact he

theorem equation_pair (m e : ℝ) (k k' a b : Four) (ψ : SpinField) (r : Four) :
    coefficients (residual m e (drive k k' a b) ψ) r =
      I • (dirac m r *ᵥ coefficients ψ r - e • interaction m k k' a b (coefficients ψ) r) := by
  rw [drive, superpose, map_sub, map_add, Pi.sub_apply, Pi.add_apply, free_residual]
  change spectrum _ r + spectrum _ r - _ = I • (dirac m r *ᵥ spectrum ψ r -
    e • interaction m k k' a b (spectrum ψ) r)
  rw [equation, equation, Complex.coe_smul, Complex.coe_smul, interaction,
    LinearMap.add_apply, Pi.add_apply, smul_add e, ← smul_add, ← smul_sub]
  congr 1
  change _ - dirac m r *ᵥ spectrum ψ r = _
  abel

theorem current (m : ℝ) (k k' a b : Four) (ψ : SpinField) (r : Four) :
    coefficients (coupling m (drive k k' a b) ψ) r =
      interaction m k k' a b (coefficients ψ) r := by
  rw [coupling, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, equation_pair,
    free_residual, ← smul_sub, smul_smul, ← sq, Complex.I_sq, neg_one_smul, one_smul]
  abel

theorem matrix_rate {x : ℝ → Spinor} {dx : Spinor} (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h : HasDerivAt x dx 0) :
    HasDerivAt (fun t => M *ᵥ x t) (M *ᵥ dx) 0 :=
  (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

abbrev Path := ℝ → SpinField

def velocity (ψ : Path) : Waves := fun r => deriv (fun t => coefficients (ψ t) r) 0

def DifferentiableModes (ψ : Path) : Prop :=
  ∀ r, DifferentiableAt ℝ (fun t => coefficients (ψ t) r) 0

theorem interaction_rate {ψ : Path} (hd : DifferentiableModes ψ)
    (m : ℝ) (k k' a b r : Four) :
    HasDerivAt (fun t => interaction m k k' a b (coefficients (ψ t)) r)
      (interaction m k k' a b (velocity ψ) r) 0 :=
  (matrix_rate (DiracModes.insertion m (r-k) a) (hd (r-k)).hasDerivAt).add
    (matrix_rate (DiracModes.insertion m (r - -k') b) (hd (r - -k')).hasDerivAt)

theorem linearize {ψ : Path} (hd : DifferentiableModes ψ)
    (m : ℝ) (k k' a b r : Four) :
    HasDerivAt (fun t => coefficients (residual m t (drive k k' a b) (ψ t)) r)
      (I • (dirac m r *ᵥ velocity ψ r - interaction m k k' a b (coefficients (ψ 0)) r)) 0 := by
  simp only [equation_pair]
  have h := ((matrix_rate (dirac m r) (hd r).hasDerivAt).sub
    ((hasDerivAt_id' (0 : ℝ)).smul (interaction_rate hd m k k' a b r))).const_smul I
  rw [zero_smul, one_smul, zero_add] at h
  exact h

/-- Solve the field equation through first order in its coupling. -/
structure FirstOrder (m : ℝ) (p k k' a b : Four) (u : Spinor) (ψ : Path) : Prop where
  initial : coefficients (ψ 0) = incoming p u
  regular : DifferentiableModes ψ
  zeroth : ∀ r, coefficients (residual m 0 (drive k k' a b) (ψ 0)) r = 0
  first : ∀ r, HasDerivAt (fun t => coefficients (residual m t (drive k k' a b) (ψ t)) r) 0 0

variable {m : ℝ} {p k k' a b : Four} {u : Spinor} {ψ : Path}

theorem FirstOrder.forced (h : FirstOrder m p k k' a b u ψ) (r : Four) :
    dirac m r *ᵥ velocity ψ r = interaction m k k' a b (incoming p u) r := by
  have hz := (linearize h.regular m k k' a b r).unique (h.first r)
  rw [h.initial] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)

theorem FirstOrder.determined (h : FirstOrder m p k k' a b u ψ) (r : Four)
    (hr : Soft.dot r r + m^2 ≠ 0) :
    velocity ψ r = free m (interaction m k k' a b (incoming p u)) r := by
  rw [fixed (solves m) r hr, ← h.forced, mulVec_mulVec,
    (electron_inverse m r hr).2, one_mulVec]

/-- A finite Fourier field which solves the equation to first order. -/
def trial (m : ℝ) (p k k' a b : Four) (u : Spinor) : Path :=
  let φ : SpinField := fun i => AddMonoidAlgebra.single p (u i)
  fun t => φ + (t : ℂ) • CovariantTree.response m (coupling m (drive k k' a b) φ)

theorem trial_modes (m : ℝ) (p k k' a b : Four) (u : Spinor) (t : ℝ) (r : Four) :
    coefficients (trial m p k k' a b u t) r = incoming p u r +
      t • free m (interaction m k k' a b (incoming p u)) r := by
  let φ : SpinField := fun i => AddMonoidAlgebra.single p (u i)
  have hin : coefficients φ = incoming p u := single_spectrum p u
  have hv : coefficients (coupling m (drive k k' a b) φ) =
      interaction m k k' a b (incoming p u) := by
    rw [← hin]
    exact funext (current m k k' a b φ)
  unfold trial
  rw [map_add, map_smul, CovariantTree.response_eq, hv, hin, Pi.add_apply, Pi.smul_apply,
    Complex.coe_smul]

theorem supported (m : ℝ) (p k k' a b : Four) (u : Spinor) (r : Four)
    (hs : r ≠ p + k) (ht : r ≠ p - k') :
    interaction m k k' a b (incoming p u) r = 0 := by
  have h₁ : r - k ≠ p := fun h => hs (sub_eq_iff_eq_add.mp h)
  have h₂ : r - -k' ≠ p := fun h => ht (by rw [sub_eq_iff_eq_add.mp h, sub_eq_add_neg])
  change DiracModes.insertion m (r-k) a *ᵥ incoming p u (r-k) +
    DiracModes.insertion m (r - -k') b *ᵥ incoming p u (r - -k') = _
  rw [incoming, incoming, if_neg h₁, if_neg h₂, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

theorem exists_solution (hu : dirac m p *ᵥ u = 0)
    (hs : Soft.dot (p+k) (p+k) + m^2 ≠ 0) (ht : Soft.dot (p-k') (p-k') + m^2 ≠ 0)
    (a b : Four) : FirstOrder m p k k' a b u (trial m p k k' a b u) := by
  have hi : coefficients (trial m p k k' a b u 0) = incoming p u := by
    funext r
    simp [trial_modes]
  have hd (r : Four) : HasDerivAt (fun t => coefficients (trial m p k k' a b u t) r)
      (free m (interaction m k k' a b (incoming p u)) r) 0 := by
    simp only [trial_modes]
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const
      (free m (interaction m k k' a b (incoming p u)) r)).const_add (incoming p u r))
  have hr : DifferentiableModes (trial m p k k' a b u) :=
    fun r => (hd r).differentiableAt
  refine ⟨hi, hr, ?_, ?_⟩
  · intro r
    rw [equation_pair, hi, zero_smul, sub_zero]
    by_cases h : r = p
    · subst r; simp [incoming, hu]
    · simp [incoming, h]
  · intro r
    have he := linearize hr m k k' a b r
    have hf : dirac m r *ᵥ free m (interaction m k k' a b (incoming p u)) r =
        interaction m k k' a b (incoming p u) r := by
      by_cases h : Soft.dot r r + m^2 ≠ 0
      · exact solves m r h _
      have hz := supported m p k k' a b u r (by rintro rfl; contradiction)
        (by rintro rfl; contradiction)
      change dirac m r *ᵥ (dirac m r)⁻¹ *ᵥ interaction m k k' a b (incoming p u) r = _
      rw [hz, Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [velocity, (hd r).deriv, hi, hf, sub_self, smul_zero] at he
    exact he

/-- Response measured by differentiation of the interaction part of
the covariant operator. No internal propagator appears in this definition. -/
def source (m : ℝ) (k k' a b : Four) (ψ : Path) (t : ℝ) (r : Four) :=
  coefficients (coupling m (drive k k' a b) (ψ t)) r

def rate (m : ℝ) (p k k' a b : Four) (ψ : Path) :=
  deriv (fun t => source m k k' a b ψ t (p+k-k')) 0

theorem FirstOrder.source_rate (h : FirstOrder m p k k' a b u ψ)
    (hs : Soft.dot (p+k) (p+k) + m^2 ≠ 0) (ht : Soft.dot (p-k') (p-k') + m^2 ≠ 0) :
    rate m p k k' a b ψ =
      let V := interaction m k k' a b
      (V * free m * V) (incoming p u) (p+k-k') := by
  simp only [rate, source, current]
  rw [(interaction_rate h.regular m k k' a b (p+k-k')).deriv]
  let A := DiracModes.insertion m (p + k - k' - k) a
  let B := DiracModes.insertion m (p + k - k' - -k') b
  let w := free m (interaction m k k' a b (incoming p u))
  change A *ᵥ velocity ψ (p+k-k'-k) + B *ᵥ velocity ψ (p+k-k' - -k') =
    A *ᵥ w (p+k-k'-k) + B *ᵥ w (p+k-k' - -k')
  rw [show p+k-k'-k = p-k' by abel, show p+k-k' - -k' = p+k by abel,
    h.determined _ ht, h.determined _ hs]

abbrev Experiment := Four → Four → Path

def mixed (m : ℝ) (p k k' a b : Four) (Ψ : Experiment) (t : ℝ) :=
  let r := p+k-k'
  source m k k' a b (Ψ a b) t r - source m k k' a 0 (Ψ a 0) t r -
    source m k k' 0 b (Ψ 0 b) t r

def amplitude (m : ℝ) (p k k' : Four) (v : Spinor) (Ψ : Experiment) (a b : Four) :=
  v ⬝ᵥ deriv (mixed m p k k' a b Ψ) 0

def Responds (m : ℝ) (p k k' : Four) (u : Spinor) (Ψ : Experiment) :=
  ∀ a b, FirstOrder m p k k' a b u (Ψ a b)

theorem perturb_zero (m : ℝ) (q : Four) : perturb m q 0 = 0 := by
  apply LinearMap.ext
  intro f
  funext r
  change DiracModes.insertion m (r-q) 0 *ᵥ f (r-q) = 0
  simp [DiracModes.insertion]

theorem Responds.derivative {Ψ : Experiment} (h : Responds m p k k' u Ψ)
    (a b : Four) : HasDerivAt (mixed m p k k' a b Ψ)
      (rate m p k k' a b (Ψ a b) - rate m p k k' a 0 (Ψ a 0) -
        rate m p k k' 0 b (Ψ 0 b)) 0 := by
  have hd (c d : Four) : HasDerivAt
      (fun t => source m k k' c d (Ψ c d) t (p+k-k')) (rate m p k k' c d (Ψ c d)) 0 := by
    simp only [source, rate, current]
    exact (interaction_rate (h c d).regular m k k' c d _).differentiableAt.hasDerivAt
  exact ((hd a b).sub (hd a 0)).sub (hd 0 b)

theorem tree_compton {Ψ : Experiment} (h : Responds m p k k' u Ψ) (v : Spinor)
    (hs : Soft.dot (p+k) (p+k) + m^2 ≠ 0) (ht : Soft.dot (p-k') (p-k') + m^2 ≠ 0) :
    PhysicalInputs.TreeCompton (amplitude m p k k' v Ψ) m p k k' u v := by
  intro a b
  rw [amplitude, (h.derivative a b).deriv,
    (h a b).source_rate hs ht, (h a 0).source_rate hs ht, (h 0 b).source_rate hs ht]
  rw [← ComptonResponse.tree_compton m p k k' u v hs ht a b, ComptonResponse.amplitude,
    ComptonResponse.read, TreeResponse.orderings _ (free m) (fun V => TreeResponse.solution V _)]
  simp only [interaction, perturb_zero, add_zero, zero_add, mul_add, add_mul, LinearMap.add_apply,
    Pi.add_apply]
  congr 1
  abel

theorem Responds.cancel {Ψ : Experiment} (h : Responds m p k k' u Ψ) (a b : Four) :
    mixed m p k k' a b Ψ 0 = 0 := by
  simp only [mixed, source, current, (h _ _).initial, interaction, perturb_zero,
    LinearMap.add_apply, LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply]
  abel

/-- Project the full equation on the outgoing free spinor and remove
the common phase. This quantity uses the original covariant derivative. -/
def projection (m : ℝ) (p k k' a b : Four) (v : Spinor) (ψ : Path) (t : ℝ) :=
  v ⬝ᵥ (I • coefficients (residual m t (drive k k' a b) (ψ t)) (p+k-k'))

def observed (m : ℝ) (p k k' a b : Four) (v : Spinor) (Ψ : Experiment) (t : ℝ) :=
  (t^2)⁻¹ • (projection m p k k' a b v (Ψ a b) t -
    projection m p k k' a 0 v (Ψ a 0) t - projection m p k k' 0 b v (Ψ 0 b) t)

theorem project {v : Spinor} (hv : v ᵥ* dirac m (p+k-k') = 0) (a b : Four)
    (φ : Path) (t : ℝ) :
    projection m p k k' a b v φ t = t • (v ⬝ᵥ source m k k' a b φ t (p+k-k')) := by
  rw [projection, equation_pair, smul_smul, ← sq, Complex.I_sq, neg_one_smul, neg_sub,
    dotProduct_sub, dotProduct_mulVec, hv, zero_dotProduct, sub_zero,
    dotProduct_smul, source, current]

/-- The mixed on-shell coefficient of the *full* equation, divided by
the coupling squared, converges to the project's Compton expression. -/
theorem limit {Ψ : Experiment} (h : Responds m p k k' u Ψ)
    {v : Spinor} (hv : v ᵥ* dirac m (p+k-k') = 0)
    (hs : Soft.dot (p+k) (p+k) + m^2 ≠ 0) (ht : Soft.dot (p-k') (p-k') + m^2 ≠ 0)
    (a b : Four) :
    Tendsto (observed m p k k' a b v Ψ) (𝓝[≠] 0) (𝓝 (compton m p k k' a b u v)) := by
  have hc : Continuous (fun w : Spinor => v ⬝ᵥ w) := continuous_const.dotProduct continuous_id
  have hd := (h.derivative a b).differentiableAt.hasDerivAt.tendsto_slope_zero
  have he := (hc.tendsto _).comp hd
  rw [← tree_compton h v hs ht a b]
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change t ≠ 0 at ht'
  change v ⬝ᵥ (t⁻¹ • (mixed m p k k' a b Ψ (0+t) - mixed m p k k' a b Ψ 0)) = _
  rw [zero_add, h.cancel, sub_zero, dotProduct_smul, observed, project hv,
    project hv, project hv, ← smul_sub, ← smul_sub, ← dotProduct_sub, ← dotProduct_sub,
    sq, mul_inv, mul_smul, inv_smul_smul₀ ht']
  rfl

/-- No response family or perturbation rules are required as inputs. -/
theorem scattering {v : Spinor} (hu : dirac m p *ᵥ u = 0)
    (hv : v ᵥ* dirac m (p+k-k') = 0)
    (hs : Soft.dot (p+k) (p+k) + m^2 ≠ 0) (ht : Soft.dot (p-k') (p-k') + m^2 ≠ 0) :
    ∃ Ψ, Responds m p k k' u Ψ ∧
      PhysicalInputs.TreeCompton (amplitude m p k k' v Ψ) m p k k' u v ∧
      ∀ a b, Tendsto (observed m p k k' a b v Ψ) (𝓝[≠] 0)
        (𝓝 (compton m p k k' a b u v)) := by
  have h : Responds m p k k' u (fun a b => trial m p k k' a b u) :=
    exists_solution hu hs ht
  exact ⟨_, h, tree_compton h v hs ht, limit h hv hs ht⟩

end
end FromAxioms.DiracResponse
