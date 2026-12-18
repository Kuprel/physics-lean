import math.RuelleGram
import math.RuelleGap

/-!
# Vacuum contractions from the isolated mass shell

Energy-momentum filters can be chosen in an open neighbourhood of the
shell. Their adjoints annihilate the vacuum. Applied to a one-particle
state they can only return a multiple of the vacuum, since any nonzero
remaining momentum would move the total mass above the shell.
-/
namespace Theory.Ruelle
open Set ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

def window (m d : ℝ) : Set Event :=
  {p | ‖p.2‖ < p.1 ∧ |massSq p - m^2| < d ∧
    m^2 < massSq p + 2 * (p.1 - ‖p.2‖) * gap m d}

theorem open_window (m d : ℝ) : IsOpen (window m d) :=
  (isOpen_lt continuous_snd.norm continuous_fst).inter
    ((isOpen_lt (continuous_massSq.sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_massSq.add (by fun_prop))))

theorem includes_shell {m d : ℝ} (hm : 0 < m) (hd : 0 < d) {p : Event}
    (he : 0 < p.1) (h : massSq p = m^2) : p ∈ window m d := by
  have h₁ : ‖p.2‖ < p.1 := by
    unfold massSq at h
    nlinarith [norm_nonneg p.2]
  have hg : 0 < gap m d := by unfold gap; positivity
  refine ⟨h₁, by simpa [h] using hd, ?_⟩
  rw [h]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h₁)) hg)

theorem mass_increase (p k : Event) (hk : ‖k.2‖ ≤ k.1) :
    massSq p + 2 * (p.1 - ‖p.2‖) * k.1 ≤ massSq (p+k) := by
  have h := (norm_add_le p.2 k.2).trans (add_le_add_right hk _)
  simp only [massSq, Prod.fst_add, Prod.snd_add]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

variable {I K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {P : Packets I H}
  {W : World H} {m d : ℝ} {v : I → K}

/-- Intermediate spectral conditions. The spacetime filter construction
derives them from the compensating dispersion phase and a compact cutoff. -/
structure Coupling (W : World H) (P : Packets I H) (m d : ℝ) (v : I → K) where
  J : K →ₗᵢ[ℂ] H
  single : ∀ i t, P.create i t W.Ω = J (v i)
  positive : ∀ i t, W.Transfer (P.create i t) (window m d)
  negative : ∀ i t, W.Transfer (adjoint (P.create i t)) {p | -p ∈ window m d}

namespace Coupling
variable (C : Coupling W P m d v)

include C

theorem annihilator (S : Isolated W m d) (i : I) (t : ℝ) : adjoint (P.create i t) W.Ω = 0 := by
  by_contra h
  obtain ⟨p,hp⟩ := W.support_ne h
  obtain ⟨k,hk,he⟩ := C.negative i t _ _ hp
  have hz : k = 0 := W.support_vacuum hk
  rw [hz, sub_zero] at he
  have hneg : ‖(-p).2‖ < (-p).1 := he.1
  have hpos : ‖p.2‖ ≤ p.1 := S.cone p (mem_iUnion.mpr ⟨_,hp⟩)
  simp only [Prod.snd_neg, Prod.fst_neg, norm_neg] at hneg
  linarith [norm_nonneg p.2]

theorem on_shell (S : Isolated W m d) (i : I) (t : ℝ) {p : Event}
    (hp : p ∈ W.spec (P.create i t W.Ω)) : massSq p = m^2 := by
  obtain ⟨k,hk,he⟩ := C.positive i t _ _ hp
  have hz : k = 0 := W.support_vacuum hk
  rw [hz, sub_zero] at he
  exact S.shell _ (mem_iUnion.mpr ⟨_,hp⟩) he.2.1

theorem vacuum_pair (S : Isolated W m d) (R : Probes P.net W) (i j : I) (t : ℝ) :
    adjoint (P.create i t) (P.create j t W.Ω) = ⟪v i, v j⟫_ℂ • W.Ω := by
  have hs : W.spec (adjoint (P.create i t) (P.create j t W.Ω)) ⊆ {0} := by
    intro k hk
    obtain ⟨q,hq,he⟩ := C.negative i t _ _ hk
    have hq' := C.on_shell S j t hq
    have he' : q-k ∈ window m d := by simpa only [mem_ofPred_eq, neg_sub] using he
    have hk' : k ∈ W.spectrum := mem_iUnion.mpr ⟨_,hk⟩
    change k = 0
    by_contra hn
    have hu := mass_increase (q-k) k (S.cone k hk')
    rw [sub_add_cancel, hq'] at hu
    have hg := S.energy_gap R hk' hn
    have hl := mul_le_mul_of_nonneg_left hg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr he'.1.le))
    exact (not_lt_of_ge ((add_le_add_right hl _).trans hu)) he'.2.2
  obtain ⟨c,hc⟩ := W.only_vacuum hs
  have he := congrArg (inner ℂ W.Ω) hc
  rw [adjoint_inner_right, C.single, C.single, LinearIsometry.inner_map_map, inner_smul_right,
    inner_self_eq_norm_sq_to_K, W.unit] at he
  simpa [he] using hc

theorem vacuum_law (S : Isolated W m d) (R : Probes P.net W) : P.VacuumLaw W.Ω v where
  unit := W.unit
  fixed i t := (C.single i t).trans (C.single i 0).symm
  kills := C.annihilator S
  pair := C.vacuum_pair S R

end Coupling
end
end Theory.Ruelle
