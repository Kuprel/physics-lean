import FromAxioms.CurvatureTranslations
import FromAxioms.GravitonMomentum

/-!
# Spectrally localized metric solutions

A scalar packet is the curvature readout of a symmetric vacuum solution,
with a square-integrable complex Fourier envelope. We use future frequency
for causal waves. Both signs of spacelike Fourier variables are retained
since boosts change the sign of their frequency. The energy test below
will exclude this entire continuum for a stable response.
-/

namespace FromAxioms.CurvaturePackets
noncomputable section
open SpinTwoSpectrum GravitonMomentum CurvatureBranch CurvatureTranslations
  Forces VariationalResponse MeasureTheory Filter Set Topology Metric
open scoped InnerProductSpace ENNReal

def allowed (p : Vec) := 0 < Wigner.interval p ∨ 0 < p 0

theorem square (p : Vec) : ksq p = Wigner.interval p := by
  simp only [ksq_eq,Wigner.interval,sq]

def Packet (a b c d e : ℝ) (f : Space) : Prop :=
  ∃ (H : Vec → Field) (g : Space), Continuous H ∧ (∀ p, Sym (H p)) ∧
    (∀ p, candidate a b c d e p (H p) = 0) ∧
    ∀ᵐ p ∂volume, f p = (scalar p (H p) : ℂ) * g p ∧ (g p ≠ 0 → allowed p)

variable {a b c d e : ℝ} {p : Vec} {f : Space}

theorem transports (hf : Packet a b c d e f) (L : Shift) :
    Packet a b c d e (translation L f) := by
  obtain ⟨H,g,hc,hs,hk,h⟩ := hf
  refine ⟨H,translation L g,hc,hs,hk,?_⟩
  filter_upwards [h,at_point L f,at_point L g] with p hp he he'
  change shift L f p = _ * shift L g p ∧ (shift L g p ≠ 0 → _)
  rw [he,he',hp.1,mul_left_comm]
  exact ⟨rfl,fun h => hp.2 (right_ne_zero_of_mul h)⟩

theorem bump (hp : allowed p) :
    ∃ g : Vec → ℂ, Continuous g ∧ HasCompactSupport g ∧ g p ≠ 0 ∧
      ∀ q, g q ≠ 0 → allowed q := by
  have ho : IsOpen {q | allowed q} := by
    exact (isOpen_lt continuous_const
      (show Continuous Wigner.interval by unfold Wigner.interval; fun_prop)).union
        (isOpen_lt continuous_const (continuous_apply 0))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  let g := fun q : Vec => Complex.ofReal (max (r - dist q p) 0)
  have vanish (q : Vec) (h : q ∉ ball p r) : g q = 0 := by
    simp [g,le_of_not_gt (mt Metric.mem_ball.mpr h)]
  refine ⟨g,by unfold g; fun_prop,HasCompactSupport.intro (isCompact_closedBall p r)
      (fun q h => vanish q (fun e => h (ball_subset_closedBall e))),?_,fun q h => ?_⟩
  · simp [g,max_eq_left hr.le,hr.ne']
  exact hsub (by_contra (fun hh => h (vanish q hh)))

theorem localize (hc : Conserves a b c d e) (h : Active a c)
    (hp : allowed p) (hn : Wigner.interval p ≠ 0) :
    ∃ f, Packet a b c d e f ∧ p ∈ (measure f).support := by
  obtain ⟨H,hc',hs,hsol,hnz⟩ := scalar_mode hc h
  obtain ⟨g,hg,hcpt,hp',hsupp⟩ := bump hp
  let R (q : Vec) : ℂ := scalar q (H q)
  have hR : Continuous R := by
    unfold R
    simp_rw [contraction]
    unfold ksq tr contract2
    fun_prop
  have l : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hcpt
  have m : MemLp (fun q => R q * g q) 2 volume :=
    (hR.mul hg).memLp_of_hasCompactSupport (hcpt.mul_left (f := R))
  refine ⟨m.toLp _,⟨H,l.toLp _,hc',hs,hsol,?_⟩,detected (hR.mul hg) m.coeFn_toLp ?_⟩
  · filter_upwards [m.coeFn_toLp,l.coeFn_toLp] with q hq he
    rw [hq,he]
    exact ⟨rfl,hsupp q⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hnz p (by rwa [square]))) hp'

theorem observable {k : Vec} {h : Field} (hs : scalar k h ≠ 0) : Observable k h := by
  by_contra he
  unfold Observable at he
  push Not at he
  exact hs (by simp [scalar,ricci,he])

def branches (a c : ℝ) : Set Vec :=
  {p | Null p ∨ (Active a c ∧ allowed p ∧ Wigner.interval p ≠ 0)}

theorem support (hc : Conserves a b c d e) (hf : Packet a b c d e f) :
    (measure f).support ⊆ closure (branches a c) := by
  obtain ⟨H,g,_,hs,hsol,h⟩ := hf
  apply Measure.support_subset_of_isClosed isClosed_closure
  change (measure f) (closure (branches a c))ᶜ = 0
  rw [CurvatureTranslations.measure,withDensity_apply_eq_zero (borel f)]
  rw [← compl_compl ({x | density f x ≠ 0} ∩ (closure (branches a c))ᶜ),← mem_ae_iff]
  filter_upwards [h] with k hk
  rintro ⟨hd,ho⟩
  have hn : f k ≠ 0 := by
    intro hz
    exact hd (by simp [density,hz])
  rw [hk.1] at hn
  have hp := hk.2 (right_ne_zero_of_mul hn)
  apply ho
  apply subset_closure
  by_cases he : Wigner.interval k = 0
  · exact Or.inl ⟨hp.resolve_left (not_lt.mpr he.le),he⟩
  have hm : Mode a b c d e k (H k) := ⟨hs k,hsol k,observable
    (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hn))⟩
  exact Or.inr ⟨active_of_nonnull hc hm (by rwa [square]),hp,he⟩

end
end FromAxioms.CurvaturePackets
