import math.RuelleCluster
import math.RuelleSpacelike

/-!
# Isolation of a massive hyperboloid forces a vacuum gap

Almost local operations with arbitrarily narrow momentum transfer probe
the vacuum spectrum. An operator on one spectral ball and a translate
of an operator on another have a nonzero product on the vacuum for some
translation. Thus the closure of the spectrum contains the sum. Adding
a soft excitation to the rest particle would contradict isolation.
-/
namespace Theory.Ruelle
open Filter Set Metric
open scoped Topology
noncomputable section

def massSq (p : Event) := p.1^2 - ‖p.2‖^2

theorem continuous_massSq : Continuous massSq := by unfold massSq; fun_prop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {W : World H}

def World.Transfer (W : World H) (A : Op H) (s : Set Event) :=
  ∀ x p, p ∈ W.spec (A x) → ∃ q ∈ W.spec x, p - q ∈ s

/-- Compact energy-momentum filters of local observables can probe every
point in the vacuum sector at arbitrarily fine resolution. -/
structure Probes (N : Net H) (W : World H) : Prop where
  covariance : Covariant N W
  probe : ∀ p ∈ W.spectrum, ∀ ε > 0, ∃ A : Op H, Almost N A ∧ A W.Ω ≠ 0 ∧
    W.Transfer A (ball p ε)

theorem Probes.add (R : Probes N W) {p q : Event} (hp : p ∈ W.spectrum) (hq : q ∈ W.spectrum) :
    p+q ∈ closure W.spectrum := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨A,ha,h₁,ht⟩ := R.probe p hp (ε/2) (half_pos hε)
  obtain ⟨B,hb,h₂,hs⟩ := R.probe q hq (ε/2) (half_pos hε)
  obtain ⟨a, hne⟩ := W.cluster ray A B h₁ h₂ (ha.commute hb.adj R.covariance)
  obtain ⟨r,hr⟩ := W.support_ne hne
  refine ⟨r, mem_iUnion.mpr ⟨_,hr⟩, ?_⟩
  obtain ⟨k,hk,hd⟩ := ht _ r hr
  rw [W.translate_spec] at hk
  obtain ⟨z,hz,hk'⟩ := hs _ k hk
  have he : z = 0 := W.support_vacuum hz
  rw [he, sub_zero, mem_ball] at hk'
  rw [mem_ball] at hd
  have hl := dist_add_add_le (r-k) k p q
  rw [sub_add_cancel, dist_comm] at hl
  linarith

structure Isolated (W : World H) (m d : ℝ) : Prop where
  massive : 0 < m
  width : 0 < d
  cone : ∀ p ∈ W.spectrum, ‖p.2‖ ≤ p.1
  rest : (m, (0 : Velocity)) ∈ W.spectrum
  shell : ∀ p ∈ W.spectrum, |massSq p - m^2| < d → massSq p = m^2

def gap (m d : ℝ) := min 1 (d / (2*m + 1))

namespace Isolated
variable {m d : ℝ} (S : Isolated W m d)
include S

omit [CompleteSpace H] in
theorem gap_pos : 0 < gap m d := by
  have := S.massive
  have := S.width
  unfold gap
  positivity

omit [CompleteSpace H] in
theorem closed_shell {p : Event} (hp : p ∈ closure W.spectrum)
    (h : |massSq p - m^2| < d) : massSq p = m^2 := by
  let A := {k | d ≤ |massSq k - m^2|} ∪ {k | massSq k = m^2}
  have hc : IsClosed A := (isClosed_le continuous_const
    (continuous_massSq.sub continuous_const).abs).union
      (isClosed_eq continuous_massSq continuous_const)
  have hs : W.spectrum ⊆ A := fun k hk => or_iff_not_imp_left.mpr
    (fun ha => S.shell _ hk (lt_of_not_ge ha))
  exact (closure_minimal hs hc hp).resolve_left (not_le_of_gt h)

theorem energy_gap (R : Probes N W) {k : Event} (hk : k ∈ W.spectrum) (hne : k ≠ 0) :
    gap m d ≤ k.1 := by
  have hm := S.massive
  have hc := S.cone k hk
  have hp : 0 < k.1 := by
    by_contra! h
    have hz := norm_eq_zero.mp (le_antisymm (hc.trans h) (norm_nonneg _))
    exact hne (Prod.ext (le_antisymm h ((norm_nonneg _).trans hc)) hz)
  by_contra! h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  have hr := (lt_div_iff₀ (by positivity : 0 < 2*m+1)).mp h₂
  have hl : 0 < massSq ((m,(0 : Velocity))+k) - m^2 := by
    simp only [massSq, Prod.fst_add, Prod.snd_add, zero_add]
    nlinarith [sq_le_sq₀ (norm_nonneg k.2) hp.le |>.mpr hc]
  have hu : massSq ((m,(0 : Velocity))+k) - m^2 < d := by
    simp only [massSq, Prod.fst_add, Prod.snd_add, zero_add]
    nlinarith [sq_nonneg ‖k.2‖]
  have e := S.closed_shell (R.add S.rest hk) (by rwa [abs_of_pos hl])
  exact (sub_pos.mp hl).ne e.symm

end Isolated
end
end Theory.Ruelle
