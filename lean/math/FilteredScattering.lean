import math.HaagRuelle
import math.LocalFilters

/-!
# Haag–Ruelle scattering for Fourier-filtered local operators

The compensating phase is one on the shell. Elsewhere in the spectrum
the compact cutoff vanishes. This gives time independence on the vacuum
and the two transfer estimates used in the contraction proof.
-/
namespace Theory.Ruelle
open MeasureTheory Filter Set DiagonalEnergy ContinuousLinearMap
open scoped InnerProductSpace SchwartzMap
noncomputable section
attribute [local instance] event_haar

variable {H M I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {W : World H} {P : Packets I H} {m d : ℝ} {v : I → Space M}

omit [CompleteSpace H] in
theorem World.symbol_sub (W : World H) (f g : 𝓢(Event,ℂ)) (p : Event) :
    W.symbol (f-g : 𝓢(Event,ℂ)) p = W.symbol f p - W.symbol g p := by
  unfold symbol
  rw [← integral_sub (W.char_mem f f.integrable p) (W.char_mem g g.integrable p)]
  exact integral_congr_ae (ae_of_all _ fun a => sub_mul (f a) (g a) _)

omit [CompleteSpace H] in
theorem World.filter_sub (W : World H) (A : Op H) (hc : Continuous (fun a => W.shift a A))
    (f g : 𝓢(Event,ℂ)) : W.filterOp A (f-g) = W.filterOp A f - W.filterOp A g := by
  rw [filterOp, filterOp, filterOp, ← integral_sub (W.integrable A f hc) (W.integrable A g hc)]
  exact integral_congr_ae (ae_of_all _ fun a => sub_smul (f a) (g a) _)

def compensation (m t : ℝ) (p : Event) : ℂ :=
  Complex.exp ((↑(t * (p.1 - Real.sqrt (‖p.2‖^2 + m^2))) : ℂ) * Complex.I)

structure Filters (W : World H) (P : Packets I H) (m d : ℝ) (v : I → Space M) where
  source : I → Op H
  test : I → ℝ → 𝓢(Event,ℂ)
  local_source : ∀ i, LocalTest P.net W (source i)
  create : ∀ i t, P.create i t = W.filterOp (source i) (test i t)
  cutoff : ∀ i, ∃ K : Set Event, IsCompact K ∧ K ⊆ window m d ∧
    ∀ p ∉ K, W.symbol (test i 0) p = 0
  phase : ∀ i t p, W.symbol (test i t) p = compensation m t p * W.symbol (test i 0) p
  J : Space M →ₗᵢ[ℂ] H
  mode : ∀ i, P.create i 0 W.Ω = J (v i)

namespace Filters
variable (F : Filters W P m d v)

theorem stationary (S : Isolated W m d) (i : I) (t : ℝ) :
    P.create i t W.Ω = F.J (v i) := by
  rw [← F.mode, F.create, F.create, ← sub_eq_zero, ← sub_apply,
    ← W.filter_sub _ (F.local_source i).2]
  let g := F.test i t - F.test i 0
  apply ext_inner_left ℂ
  intro y
  rw [inner_zero_right]
  apply (W.smear (F.source i) g (F.local_source i).2).vanish g.integrable
  intro z hz p hp
  have he : z = 0 := W.support_vacuum hz
  rw [he, sub_zero, World.symbol_sub, F.phase]
  obtain ⟨K,_,hw,hf⟩ := F.cutoff i
  by_cases hk : p ∈ K
  · have hs := S.shell p (mem_iUnion.mpr ⟨_,hp⟩) (hw hk).2.1
    have h₀ := (norm_nonneg p.2).trans (hw hk).1.le
    have hq : ‖p.2‖^2 + m^2 = p.1^2 := by unfold massSq at hs; linarith
    simp [compensation, hq, Real.sqrt_sq h₀]
  · rw [hf p hk, mul_zero, sub_zero]

def coupling (S : Isolated W m d) : Coupling W P m d v where
  J := F.J
  single := F.stationary S
  positive i t := by
    obtain ⟨K,hc,hw,hf⟩ := F.cutoff i
    rw [F.create]
    have h := (W.smear (F.source i) (F.test i t) (F.local_source i).2).transfer
      (F.test i t).integrable hc (fun p hp => by rw [F.phase, hf p hp, mul_zero])
    intro x p hp
    obtain ⟨q,hq,hq'⟩ := h x p hp
    exact ⟨q,hq,hw hq'⟩
  negative i t := by
    obtain ⟨K,hc,hw,hf⟩ := F.cutoff i
    rw [F.create]
    have h := (W.smear (F.source i) (F.test i t) (F.local_source i).2).reverse_transfer
      (F.test i t).integrable hc (fun p hp => by rw [F.phase, hf p hp, mul_zero])
    intro x p hp
    obtain ⟨q,hq,hq'⟩ := h x p hp
    exact ⟨q,hq,hw hq'⟩

end Filters

theorem scattering (S : Isolated W m d) (R : Regular P.net W) (F : Filters W P m d v)
    (B : Bands P.vel v) (L : P.Backward) :
    ∃ incoming outgoing : Bose M →ₗᵢ[ℂ] H, P.WaveMap W.Ω v atBot incoming ∧
      P.WaveMap W.Ω v atTop outgoing :=
  haag_ruelle S R.probes (F.coupling S) B L

end
end Theory.Ruelle
