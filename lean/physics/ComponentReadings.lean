import physics.Axioms
import math.ComponentReadings
import physics.ExperimentalConditions
import physics.HistoryReadings

namespace Theory
noncomputable section
open Filter Topology MeasureTheory Axioms ExperimentalConditions LaboratoryLimit LocalVacuum
  HistoryReadings LorentzSpectrum ObserverSpectrum
open scoped ComplexConjugate

variable {A ι F E : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Lab A ι F} {n : ℕ}

open ComponentReadings (up down indices)

namespace ComponentReadings
variable {P : Panel ι F E n} {z : State A} (d : ComponentMeasurements L z P)
  {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ι → ℝ → ℕ → ℝ → Prop}
  (spectrumBound : A24 s)
  (copies : ∀ i, A25 s vac (ObserverReadings.windows (P.μ i)) (prep i))

include d in
theorem involution : Function.Involutive P.adj := by
  intro i
  apply d.distinguish
  ext f
  have h := congrArg star (d.reversal i f)
  rw [star_star,d.reversal,d.flip] at h
  exact h.symm

include d in
/-- A silent component needs a separate check. A single nonzero reading
settles every other case, including tests with a zero reading. -/
theorem finite_bin (i f) (k : ℕ) :
    IntegrableOn (fun p => ‖P.fourier f p‖^2) (Metric.closedBall 0 (k:ℝ)) (P.μ i) := by
  by_cases silent : ∀ v, z.ket (L.source i v) = 0
  · exact d.finiteBin i silent f k
  let Q := z.ket.comp (L.source i)
  have mono : Monotone (fun k : ℕ => Metric.closedBall (0 : Four) (k:ℝ)) :=
    fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  refine bins_of_active mono P.fourier Q (μ := P.μ i) ?_ (not_forall.mp silent) f k
  intro v
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_to_complex]
  change Tendsto _ _ (𝓝 (inner ℂ (z.ket (L.source i v)) (z.ket (L.source i v))).re)
  rw [z.pair]
  exact d.read i v

include d in
theorem finite (i f) : Integrable (fun p => ‖P.fourier f p‖^2) (P.μ i) := by
  have cover : AECover (P.μ i) atTop (fun k : ℕ => Metric.closedBall 0 (k:ℝ)) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  exact cover.integrable_of_integral_tendsto_of_nonneg_ae _ (finite_bin d i f)
    (ae_of_all _ fun _ => sq_nonneg _) (d.read i f)

include d in
theorem second (i f) : (z.mean (star (L.source i f) * L.source i f)).re =
    ∫ p, ‖P.fourier f p‖^2 ∂P.μ i := by
  have cover : AECover (P.μ i) atTop (fun k : ℕ => Metric.closedBall 0 (k:ℝ)) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique (d.read i f) (cover.integral_tendsto_of_countably_generated
    (finite d i f))

def packets (d : ComponentMeasurements L z P) (spectrumBound : A24 s)
    (copies : ∀ i, A25 s vac (ObserverReadings.windows (P.μ i)) (prep i))
    (i) : Packets E (up P i) (down P i) := by
  have bounds := (SpectralBudgets.growth_iff
    (ObserverReadings.positivity spectrumBound (copies i))).mp (d.budget i)
  letI := bounds.1
  let boost (x : ℝ) : E →ₗᵢ[ℝ] E :=
    ⟨P.boost i x,fun v => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (d.preserve i x v)⟩
  exact ObserverReadings.packets spectrumBound (copies i) bounds.2 (P.state i)
    (d.intensity i) boost (d.calibrated i)

variable (w : HistoryReadings.Presentation L) (T : Translates z (histories w))

def components (w : HistoryReadings.Presentation L) (d : ComponentMeasurements L z P) (spectrumBound : A24 s)
    (copies : ∀ i, A25 s vac (ObserverReadings.windows (P.μ i)) (prep i)) :
    Components z (histories w) E n where
  adj := P.adj
  «conj» := P.reverse
  reverse := d.reversal
  up := up P
  down := down P
  rank := rank P
  packets := packets d spectrumBound copies
  fourier := P.fourier
  second := second d
  finite := finite d

local notation "M₀" => multiplet z (histories w) T (components w d spectrumBound copies)

theorem interacting_field_model :
    let M := M₀
    Function.Involutive M.adj ∧ (∀ i, M.up (M.adj i) = M.up i) ∧
      (∀ i, M.down (M.adj i) = M.down i) ∧
      (∀ i, ∀ᵐ p ∂(M.S i).μ, forward p) ∧
      InteractingStatistics.cyclic (fun i => M.X i) M.sep M.Ω ∧
      Nonempty (SpectralFields.LinearTests (field M)) := by
  exact ⟨involution d,fun i => (d.perm i).count_eq true,fun i => (d.perm i).count_eq false,
    fun i => (spectralData ((M₀).S i)).support,
    (M₀).vacuum,⟨ObserverSpectrum.linear M₀⟩⟩

end ComponentReadings

namespace ComponentReadings
variable {P : Panel ι F E n} {z : State A} (w : HistoryReadings.Presentation L)
  (T : Translates z (histories w)) (d : ComponentMeasurements L z P)
  {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ι → ℝ → ℕ → ℝ → Prop}
  (spectrumBound : A24 s)
  (copies : ∀ i, A25 s vac (ObserverReadings.windows (P.μ i)) (prep i))
local notation "M₀" => multiplet z (histories w) T (components w d spectrumBound copies)

theorem spacelike_field_tests {i} (h : SpacelikeProbes L z P i) :
    ∃ v, (M₀).X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests (field M₀) i) := by
  obtain ⟨⟨v,hv⟩,test,l,r,e,pairs⟩ := h
  choose f g hf hg sep left right using pairs
  unfold E61 at e
  refine ⟨v,?_,⟨⟨f,g,hf,hg,?_,test,transverse,?_⟩⟩⟩
  · change z.representation (L.source i v) ≠ 0
    intro hz
    rw [← z.pair,← z.create,hz,LinearMap.zero_apply,inner_zero_left,Complex.zero_re] at hv
    exact lt_irrefl 0 hv
  · intro k x hx y hy
    obtain ⟨⟨s,_⟩,t,_⟩ := sep k x hx y hy
    rw [abs_lt]
    constructor <;> linarith [neg_le_abs (x.2-y.2)]
  · intro k p
    change inner ℂ (P.fourier (f k) p) (P.fourier (g k) p) = _
    rw [left k p,right k p,product,e]
    rfl
end ComponentReadings
end
end Theory
