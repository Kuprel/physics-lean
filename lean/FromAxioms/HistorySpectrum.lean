import FromAxioms.LaboratoryCluster
import FromAxioms.SpectralCharacters

/-!
# Spectral tests on the histories themselves

Test one real energy distribution for a history against its own
translations. Time composition and translation invariance determine
the pairwise inner products of the orbit. Reconstruct every mixed
coefficient, even against a vector in the completed Hilbert space.
No energy measurement on such an arbitrary vector is required.
-/
namespace FromAxioms.HistorySpectrum
open MeasureTheory ComplexConjugate SpectralUniqueness SpectralCharacters
  HistoryStatistics LaboratoryLimit LaboratoryCluster LocalVacuum
noncomputable section

/-- S3 on compact windows of a single nonnegative spectral measure. -/
def autocorrelation (f : ℝ → ℂ) :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    (∀ K : Set ℝ, IsCompact K → 0 ≤ ∫ p in K, p ∂μ) ∧
    ∀ t : ℝ, f t = ∫ p, wave p t ∂μ

theorem phase (L : StrongDual ℝ ℝ) (p : ℝ) : e L p = wave p (L 1) := by
  have he : L p = p * L 1 := by
    simpa [smul_eq_mul] using L.map_smul p (1:ℝ)
  rw [e,he,Complex.ofReal_mul,wave]
  ring_nf

section Orbit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : ℝ → H} {f : ℝ → ℂ}

/-- The spectral realization of the orbit follows just from its Gram matrix. -/
theorem orbit (μ : Measure ℝ) [IsFiniteMeasure μ]
    (data : ∀ t : ℝ, f t = ∫ p, wave p t ∂μ)
    (gap : ∀ s t, inner ℂ (u s) (u t) = f (t-s)) :
    ∃ J : Lp ℂ 2 μ →ₗᵢ[ℂ] H, ∀ L : StrongDual ℝ ℝ, J (vec μ L) = u (L 1) := by
  refine CyclicIsometry.extension (vec μ) (fun L => u (L 1)) total ?_
  intro K L
  rw [SpectralCharacters.gram,gap,data,charFunDual_apply]
  exact integral_congr_ae (ae_of_all _ (phase (L - K)))

theorem mixed (h : autocorrelation f) (gap : ∀ s t, inner ℂ (u s) (u t) = f (t-s))
    (v : H) : resolved (fun t => inner ℂ v (u t)) := by
  obtain ⟨μ,fin,win,data⟩ := h
  obtain ⟨J,hJ⟩ := orbit μ data gap
  let y := ContinuousLinearMap.adjoint J.toContinuousLinearMap v
  have hi : Integrable (fun p => conj (y p)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp
      ((Lp.memLp y).integrable (by norm_num))
  refine ⟨μ,_,inferInstance,hi,win,fun t => ?_⟩
  let L := ContinuousLinearMap.toSpanSingleton ℝ t
  have eq : L 1 = t := by simp [L]
  have he : inner ℂ v (u t) = inner ℂ y (vec μ L) := by
    rw [show u t = J (vec μ L) by rw [hJ,eq]]
    exact (ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap _ v).symm
  dsimp only
  rw [he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vec_ae (μ := μ) L] with p hp
  rw [hp,phase,eq,RCLike.inner_apply,mul_comm]

end Orbit

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)

/-- Composition in the two timelike directions is a condition on the
history labels, before taking expectations or building a Hilbert space. -/
def compose := ∀ t u v w a, B.move t u (B.move v w a) = B.move (t+v) (u+w) a

structure Diagonal (s : State A) : Prop where
  first : ∀ a, autocorrelation (fun t => s.mean (star a * B.move t 0 a))
  second : ∀ a, autocorrelation (fun u => s.mean (star a * B.move 0 u a))

variable (s : State A)

theorem difference (hc : compose B) (inv : ∀ t u a, s.mean (B.move t u a) = s.mean a)
    (t u v w : ℝ) (a : A) :
    inner ℂ (s.model.j (B.move t u a)) (s.model.j (B.move v w a)) =
      s.mean (star a * B.move (v-t) (w-u) a) := by
  change inner ℂ (s.ket (B.move t u a)) (s.ket (B.move v w a)) = _
  rw [s.pair,← inv t u (star a * _),map_mul (B.move t u),map_star (B.move t u),hc,
    add_sub_cancel,add_sub_cancel]

theorem windows (hc : compose B) (inv : ∀ t u a, s.mean (B.move t u a) = s.mean a)
    (d : Diagonal B s) : EnergyWindows B s where
  along₁ v a u := mixed (d.first a) (fun r t => by
    simpa only [sub_self] using difference B s hc inv r u t u a) v
  along₂ v a t := mixed (d.second a) (fun r u => by
    simpa only [sub_self] using difference B s hc inv t r t u a) v

open QubitFromModel QuantumConsequences QuantumTheory LabInterference
variable {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {X : Set V} {M : Model ρ X systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A)

/-- MapID general-spin-statistics. Only self-correlations of actual
histories are tested spectrally. The spin conclusion still uses the
component data and causal control experiments in Law. -/
theorem general_spin_statistics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : generated A) (hc : compose B) (hu : uniform rules P B) :
    (∃ s : State A, approximable rules P s) ∧
    ∃ D : Port (ops 2), ∀ s : State A, approximable rules P s →
      Diagonal B s → ∃ T : Translates s B, Law B s T D E := by
  obtain ⟨ha,D,hd⟩ := LaboratoryCluster.general_spin_statistics h rules P B E hu
  refine ⟨ha,D,fun state hs d => ?_⟩
  obtain ⟨inv,law⟩ := hd state hs
  exact law (windows B state hc inv d)

end
end FromAxioms.HistorySpectrum
