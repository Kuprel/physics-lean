import FromAxioms.ScalarWaves

/-!
# External radiation from physical vector and tensor waves

For a non-gauge solution of the vacuum wave equation the required
transversality follows. A spin-two polarization need not be given as a
helicity square. The residue is the contraction of the actual transverse
traceless tensor with the momentum twice.
-/
namespace FromAxioms.PhysicalEmission
noncomputable section
open QEDScattering ScalarWaves ScalarExchange Emission TreePoles Filter Topology
open HigherSpin (mink)
open Forces (minkowski)

variable {D : Model} {F : Vertex}

/-- An angular factor on each line. -/
def OnLine (D : Model) (F : Vertex) (f : Four → ℂ) :=
  ∀ (g m : ℝ) (p : Four) (s t : ℝ), F g m p (p + (s*t) • D.q) = 2 * g * f p

def coefficient (D : Model) (f : Four → ℂ) :=
  (∑ i, D.weights i * f (D.p i) / mink (D.P i) D.Q) * D.hard

/-- Isolate the pole without choosing a factorization of the polarization. -/
theorem isolate (h : D.Channel) {f : Four → ℂ} (hl : OnLine D F f) :
    Expansion (D.radiation F) (coefficient D f) := by
  have k := D.kinematics h
  have he (i : Leg) : D.legVertex F i = fun _ => 2 * D.charge i * f (D.p i) :=
    funext (hl (D.charge i) (D.mass i) (D.p i) (sign i))
  have hm : D.middleVertex F = fun _ => 2 * D.G * f D.K :=
    funext (hl D.G D.M D.K (-1))
  have hd (i : Leg) : DifferentiableAt ℝ (D.numerator F i) 0 := by
    unfold Model.numerator
    rw [he]
    exact (differentiableAt_const _).mul
      ((differentiableAt_const _).div (D.denom_reg (side i)) (D.denom_ne h _))
  have hr : ContinuousAt (D.internal F) 0 := by
    unfold Model.internal
    rw [hm]
    exact continuousAt_const.div
      (continuousAt_const.mul (D.denom_reg (-1)).continuousAt)
      (mul_ne_zero (D.denom_ne h 0) (D.denom_ne h (-1)))
  have hc : reduced D.P D.Q (fun i => sign i) (D.numerator F) 0 = coefficient D f := by
    rw [reduced, coefficient, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Model.numerator, he, Model.weights, Model.hard, D.denom_zero, D.denom_zero]
    rcases k.sign i with hs | hs <;> simp only [hs] <;> ring
  rw [D.attachments, ← hc]
  exact TreePoles.isolate k _ _ hd hr

def Forced (D : Model) (F : Vertex) (c : ℂ) :=
  (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ W, D.Solution F t W) ∧
  ∀ U : ℝ → Fields, (∀ᶠ t in 𝓝[>] (0 : ℝ), D.Solution F t (U t)) →
    Expansion (fun t => (U t).amplitude D) c

theorem forced (h : D.Channel) {f : Four → ℂ} (hl : OnLine D F f) :
    Forced D F (coefficient D f) := by
  refine ⟨(D.realizable F h).mono fun _ ht => ⟨_,ht⟩, ?_⟩
  intro U hu
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), (U t).amplitude D = D.radiation F t := by
    filter_upwards [hu, self_mem_nhdsWithin,
      (D.no_internal_pole h).filter_mono nhdsWithin_le_nhds] with t hw ht hd
    exact D.unique F h (show 0 < t from ht).ne' hd hw
  obtain ⟨h₁,d,h₂⟩ := isolate h hl
  exact ⟨h₁.congr' (he.mono fun _ hτ => congrArg (_ * ·) hτ.symm),
    d, h₂.congr' (he.mono fun _ hτ => congrArg (· - _) hτ.symm)⟩


/-- Hard data only. The soft momentum is required to be separated from
the hard collinear poles. Its dispersion relation is left to the field. -/
structure Hard (D : Model) : Prop where
  balance : D.p 0 + D.p 1 = D.p 2 + D.p 3
  massive : 0 < D.M
  shell : ∀ i, minkowski (D.p i) (D.p i) = -(D.mass i)^2
  away : ∀ i, minkowski (D.p i) D.q ≠ 0
  off : minkowski D.K D.K + D.M^2 ≠ 0

theorem Hard.nonzero (h : Hard D) : D.q ≠ 0 := by
  intro he
  exact h.away 0 (by rw [he, map_zero])

theorem Hard.channel (h : Hard D) (hq : minkowski D.q D.q = 0) : D.Channel :=
  ⟨h.balance, h.massive, h.shell, hq, h.away, h.off⟩

def electric (a : Four) : Vertex := fun g m p r =>
  insertion (charged g m (r-p) a) p r

def gravitational (E : MetricVertex.Polarization) : Vertex := fun g m p r =>
  insertion (metric g m (r-p) E) p r

/-- Maxwell dynamics fixes the wave conditions and the external
photon residue for every first-order scalar scattering solution. -/
theorem vector (h : Hard D) {a : Four} (hw : Forces.candidate1 1 (-1) D.q a = 0)
    (hn : ¬ ∃ c : ℝ, a = c • D.q) :
    PremiseLinks.MasslessTransverse minkowski D.q a ∧
      Forced D (electric a) (coefficient D fun p => minkowski p a) := by
  have he := RadiativeModes.photon _ _ h.nonzero hw hn
  refine ⟨he, forced (h.channel he.1) ?_⟩
  intro g m p s t
  rw [electric, ScalarWaves.photon, PremiseLinks.scalarVertex]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    he.2, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Linearized gravity supplies a TT representative. This statement
includes the contribution of all the regular internal radiation. -/
theorem tensor (h : Hard D) {H : RadiativeModes.Tensor} (hs : ∀ i j, H i j = H j i)
    (hw : RadiativeModes.Vacuum D.q H) (hn : RadiativeModes.Physical D.q H) :
    minkowski D.q D.q = 0 ∧ ∃ ξ, let E := RadiativeModes.polarization (H - Forces.pureGauge D.q ξ)
      E ≠ 0 ∧ Soft.metricTrace E = 0 ∧ (∀ v, E D.q v = 0) ∧
      Forced D (gravitational E) (coefficient D fun p => E p p) := by
  obtain ⟨hq,ξ,he,hs',ht,htr⟩ := RadiativeModes.physical_polarization h.nonzero hs hw hn
  refine ⟨hq, ξ, he, htr, ht, forced (h.channel hq) ?_⟩
  intro g m p s t
  rw [gravitational, ScalarWaves.graviton _ _ _ _ _ hs', PremiseLinks.gravitonVertex,
    hs' p (p + (s*t) • D.q)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ht, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul]
  ring

end
end FromAxioms.PhysicalEmission
