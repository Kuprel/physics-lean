import math.FilterTails

/-!
# Constructing narrow spectral probes in a cyclic local net

A closed, isotone local algebra contains each bounded-region truncation
of a smeared observable. Vacuum cyclicity supplies an observable with
nonzero weight in any open part of the spectrum. The Fourier plateau
keeps that component while removing transfer outside the larger ball.
-/
namespace Theory.Ruelle
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section

attribute [local instance] event_haar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {W : World H} {A : Op H}

def LocalTest (N : Net H) (W : World H) (A : Op H) :=
  (∃ r : ℝ, A ∈ N.alg (box r)) ∧ Continuous (fun a => W.shift a A)

structure Regular (N : Net H) (W : World H) : Prop where
  covariance : Covariant N W
  isotone : Monotone N.alg
  linear : ∀ s, ∃ L : Submodule ℂ (Op H), (L : Set (Op H)) = N.alg s ∧ IsClosed (L : Set (Op H))
  cyclic : CyclicIsometry.Total (fun a : {B : Op H // LocalTest N W B} => a.val W.Ω)

namespace Regular
variable (R : Regular N W)
include R

theorem truncation {r t : ℝ} (ha : A ∈ N.alg (box r))
    (hc : Continuous (fun a => W.shift a A)) (f : 𝓢(Event,ℂ)) (ht : 2*r ≤ t) :
    W.truncate A f t ∈ N.alg (box t) := by
  obtain ⟨L,hL,hl⟩ := R.linear (box t)
  have : IsClosed (L : Set (Op H)) := hl
  rw [← hL]
  apply (Submodule.Quotient.mk_eq_zero L).mp
  change L.mkQL (∫ a in closedBall 0 (t/16), W.integrand A f a) = 0
  rw [← L.mkQL.integral_comp_comm (W.integrable A f hc).integrableOn]
  apply integral_eq_zero_of_ae
  apply ae_restrict_of_forall_mem measurableSet_closedBall
  intro a h
  apply (Submodule.Quotient.mk_eq_zero L).mpr
  apply L.smul_mem
  change W.shift a A ∈ (L : Set (Op H))
  rw [hL]
  refine R.isotone ?_ (R.covariance a _ A ha)
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  have hu : ‖a‖ ≤ t/16 := by simpa [mem_closedBall] using h
  have h₁ : |a.1| ≤ t/16 := (Real.norm_eq_abs _).symm.le.trans ((norm_fst_le a).trans hu)
  have h₂ := (norm_snd_le a).trans hu
  exact ⟨(abs_add_le a.1 z.1).trans (by linarith), (norm_add_le a.2 z.2).trans (by linarith)⟩

theorem almost (h : LocalTest N W A) (f : 𝓢(Event,ℂ)) : Almost N (W.filterOp A f) := by
  obtain ⟨⟨r,ha⟩,hc⟩ := h
  refine ⟨fun t => if 2*r ≤ t then W.truncate A f t else 0, ?_, ?_⟩
  · intro t _
    dsimp only
    split
    · exact R.truncation ha hc f ‹_›
    · obtain ⟨L,hL,_⟩ := R.linear (box t)
      rw [← hL]
      exact L.zero_mem
  · apply (W.tails A f hc).congr
    filter_upwards [eventually_ge_atTop (2*r)] with t ht
    rw [ite_eq_left ht]

theorem excite {p : Event} (hp : p ∈ W.spectrum) {U : Set Event} (hu : U ∈ 𝓝 p) :
    ∃ A : Op H, LocalTest N W A ∧ (W.spec (A W.Ω) ∩ U).Nonempty := by
  obtain ⟨x,hx⟩ := mem_iUnion.mp hp
  have he := (Measure.mem_support_iff_forall p).mp hx U hu
  by_contra! hn
  have hfull : W.D.nullSpace U = ⊤ := by
    apply CyclicIsometry.full R.cyclic (W.D.closed U)
    intro a
    apply (W.D.null_iff _ U).mpr
    by_contra h
    obtain ⟨q,hq,hq'⟩ := Measure.nonempty_inter_support_of_pos (pos_of_ne_zero h)
    have hm : q ∈ W.spec (a.val W.Ω) ∩ U := ⟨hq',hq⟩
    rw [hn a.val a.property] at hm
    exact hm
  have hz : x ∈ W.D.nullSpace U := by rw [hfull]; trivial
  exact he.ne' ((W.D.null_iff _ _).mp hz)

theorem probes : Probes N W := by
  refine ⟨R.covariance, ?_⟩
  intro p hp ε hε
  obtain ⟨f,hf,hs⟩ := W.plateau p (half_pos hε)
  let U := interior {q | W.symbol f q = 1}
  have hu : U ∈ 𝓝 p := interior_mem_nhds.2 hf
  obtain ⟨A,ha,q,hq,hq'⟩ := R.excite hp hu
  obtain ⟨y,hy,hne⟩ := World.detect hq (isOpen_interior.mem_nhds hq')
  have he := W.smear A f ha.2
  refine ⟨W.filterOp A f,R.almost ha f,?_,?_⟩
  · intro hz
    have h := he.constant f.integrable W.Ω y 1 (fun z hz' k hk => by
      have h₁ : z = 0 := W.support_vacuum hz'
      rw [h₁,sub_zero]
      exact @interior_subset _ _ {q | W.symbol f q = 1} k (hy hk))
    rw [hz,inner_zero_right,one_mul] at h
    exact hne h.symm
  · have h := he.transfer f.integrable (isCompact_closedBall p (ε/2))
      (fun q hq => hs q (fun hq' => hq (ball_subset_closedBall hq')))
    intro x k hk
    obtain ⟨z,hz,hz'⟩ := h x k hk
    exact ⟨z,hz,closedBall_subset_ball (half_lt_self hε) hz'⟩

end Regular
end
end Theory.Ruelle
