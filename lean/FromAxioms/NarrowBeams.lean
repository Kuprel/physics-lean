import FromAxioms.FinalCoordinates
import FromAxioms.ImpactParameter

/-!
# Differential cross sections from narrow incoming packets

Use a single nonsingular incoming chart. Coordinates are total
four-momentum and the first particle's transverse momentum. At fixed
outgoing coordinates y, first integrate the impact probability and
then the total momentum. The packet density is normalized in the
product shell measure written in these coordinates.
-/
namespace FromAxioms.PacketScattering
noncomputable section
open Real Set Filter MeasureTheory Topology
open scoped InnerProductSpace FourierTransform

abbrev Chart := Four × Plane
abbrev Wave := Chart → ℂ

structure Packets (F : Chart → ℝ) (x₀ : Chart) where
  wave : ℕ → Wave
  positive : ∀ n, ∀ᵐ x ∂volume, 0 ≤ weight (F x) (wave n x)
  finite : ∀ n, Integrable (fun x => weight (F x) (wave n x))
  unit : ∀ n, (∫ x, weight (F x) (wave n x)) = 1
  narrows : ∀ U ∈ 𝓝 x₀, ∀ᶠ n in atTop, ∀ᵐ x ∂volume, wave n x ≠ 0 → x ∈ U

variable {F : Chart → ℝ} {x₀ : Chart} (p : Packets F x₀)

theorem average {g : Chart → ℝ} (hc : ContinuousAt g x₀)
    (hi : ∀ n, Integrable (fun x => weight (F x) (p.wave n x) * g x)) :
    Tendsto (fun n => ∫ x, weight (F x) (p.wave n x) * g x) atTop (𝓝 (g x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : {x | dist (g x) (g x₀) < ε/2} ∈ 𝓝 x₀ :=
    hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [p.narrows _ hd] with n hn
  let w := fun x => weight (F x) (p.wave n x)
  have he : (∫ x, w x * g x₀) = g x₀ := by rw [integral_mul_const,p.unit,one_mul]
  change dist (∫ x, w x * g x) (g x₀) < ε
  rw [dist_eq_norm,← he,← integral_sub (hi n) ((p.finite n).mul_const _)]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  refine lt_of_le_of_lt (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
    ((p.finite n).mul_const (ε/2)) ?_) ?_
  · filter_upwards [p.positive n,hn] with x hw hx
    simp only [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg hw]
    by_cases h : p.wave n x = 0
    · simp [weight,h]
    have hb : dist (g x) (g x₀) < ε/2 := hx h
    rw [Real.dist_eq] at hb
    exact mul_le_mul_of_nonneg_left hb.le hw
  · rw [integral_mul_const,p.unit,one_mul]
    exact half_lt_self hε


def slice (F : Chart → ℝ) (ψ A : Wave) (P : Four) :=
  kernel (fun u => F (P,u)) (fun u => ψ (P,u)) (fun u => A (P,u))

def probability (F : Chart → ℝ) (ψ A : Wave) (ρ : Four → ℝ)
    (h : ∀ P, MemLp (slice F ψ A P) 2 volume) :=
  ∫ P, ρ P * (∫ b, ‖impact ((h P).toLp _) b‖^2)

theorem packet_formula (ψ A : Wave) (ρ : Four → ℝ)
    (h : ∀ P, MemLp (slice F ψ A P) 2 volume)
    (hi : Integrable (fun x => weight (F x) (ψ x) * differential (F x) (ρ x.1) (A x))) :
    probability F ψ A ρ h =
      ∫ x, weight (F x) (ψ x) * differential (F x) (ρ x.1) (A x) := by
  rw [probability,Measure.volume_eq_prod] at *
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with P
  exact integrate_impact (F := fun u => F (P,u)) (ψ := fun u => ψ (P,u))
    (A := fun u => A (P,u)) (h P) (ρ P)

def phase {C : Optical.Channel} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    (c : Coordinates C Y ν) (r : ℕ) (y : Y) (P : Four) :=
  c.jac P y / (r.factorial : ℝ)

theorem cross_section {C : Optical.Channel} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    (c : Coordinates C Y ν) (r : ℕ) (y : Y) (A : Wave)
    (hc : ContinuousAt F x₀) (hA : ContinuousAt A x₀)
    (hρ : ContinuousAt (fun P => c.jac P y) x₀.1)
    (h : ∀ n P, MemLp (slice F (p.wave n) A P) 2 volume)
    (hi : ∀ n, Integrable (fun x => weight (F x) (p.wave n x) *
      differential (F x) (phase c r y x.1) (A x)))
    {p₁ p₂ : Four} (hf : F x₀ = invariant p₁ p₂) (hn : F x₀ ≠ 0) :
    Tendsto (fun n => probability F (p.wave n) A (phase c r y) (h n))
      atTop (𝓝 ((2*π)^4 * c.jac x₀.1 y * ‖A x₀‖^2 /
        ((r.factorial:ℝ) * invariant p₁ p₂))) := by
  have hg : ContinuousAt (fun x => differential (F x) (phase c r y x.1) (A x)) x₀ := by
    have he : ContinuousAt (fun x : Chart => c.jac x.1 y) x₀ :=
      hρ.comp continuousAt_fst
    unfold differential phase
    exact ((continuousAt_const.mul (he.div_const _)).mul (hA.norm.pow _)).div hc hn
  have hs := average p hg hi
  have he : differential (F x₀) (phase c r y x₀.1) (A x₀) =
      (2*π)^4 * c.jac x₀.1 y * ‖A x₀‖^2 / ((r.factorial:ℝ) * invariant p₁ p₂) := by
    rw [differential,phase,← hf]
    field_simp
  rw [he] at hs
  exact hs.congr (fun n => (packet_formula _ _ _ (h n) (hi n)).symm)


end
end FromAxioms.PacketScattering
