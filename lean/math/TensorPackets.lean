import math.SinglePackets
import math.TensorHelicity
import math.DispersiveCutoffs

/-!
# Continuous spin-two packets at both helicities and every low momentum
-/
namespace Theory.TensorWaves
noncomputable section
open DispersiveWave SymmetricPackets MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

abbrev Label := Momentum × Fin 2

def allowed (s : ℝ) (r : Regulator) := {k : Momentum | keep s r ‖k‖}

def modes (s : ℝ) (r : Regulator) : Measure Label :=
  (volume.restrict (allowed s r)).prod Measure.count

instance (s : ℝ) (r : Regulator) : SigmaFinite (modes s r) := by
  unfold modes
  infer_instance

def quantum (s h : ℝ) (r : Regulator) (z : Label) :=
  h * frequency s r ‖z.1‖

variable {s h : ℝ} (r : Regulator)

theorem measured (s h : ℝ) : Measurable (quantum s h r) := by
  unfold quantum frequency q
  exact Continuous.measurable (by fun_prop)

abbrev States (s : ℝ) (r : Regulator) := Fock (modes s r)

def H (s h : ℝ) (r : Regulator) : States s r →ₗ.[ℂ] States s r :=
  hamiltonian (modes s r) (measured r s h)

def U (s h : ℝ) (r : Regulator) :=
  evolution (modes s r) (measured r s h) h

theorem quantum_nonneg (hs : 0 < s) (hh : 0 < h) (z : Label) : 0 ≤ quantum s h r z := by
  have hr := r.property.1
  unfold quantum frequency q
  positivity

theorem interior {k : Momentum} (hk : k ≠ 0) (hl : q s ‖k‖ ≤ 1/2) :
    allowed s r ∈ 𝓝 k := by
  have h : Continuous (fun k : Momentum => r.val * q s ‖k‖) := by unfold q; fun_prop
  have a := mul_le_mul_of_nonneg_left hl r.property.1
  have b := r.property.2
  have bound : r.val*q s ‖k‖ < 1 := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt (norm_pos_iff.mpr hk),
    h.continuousAt.eventually_lt_const bound] with y hy hz
  exact ⟨hy,hz.le⟩

def window (k : Momentum) (σ : Fin 2) (d : ℝ) : Set Label :=
  Metric.ball k d ×ˢ {σ}

theorem window_measure {k : Momentum} {d} (hd : 0 < d)
    (ha : Metric.ball k d ⊆ allowed s r) (σ : Fin 2) :
    0 < modes s r (window k σ d) ∧ modes s r (window k σ d) < ∞ := by
  rw [modes,window,Measure.prod_prod,Measure.count_singleton,mul_one,
    Measure.restrict_apply Metric.isOpen_ball.measurableSet,inter_eq_self_of_subset_left ha]
  exact ⟨Metric.isOpen_ball.measure_pos _ ⟨k,Metric.mem_ball_self hd⟩,measure_ball_lt_top⟩

/-- Every low momentum and each helicity can be probed in the
one-particle sector to arbitrary energy and momentum accuracy. -/
theorem resolve {k : Momentum} (hk : k ≠ 0) (hl : q s ‖k‖ ≤ 1/2)
    (σ : Fin 2) (h : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ u : (H s h r).domain, 0 < ‖u.val‖ ∧
      (∀ᵐ z ∂space (modes s r), u.val z ≠ 0 → z ∈ single (window k σ d)) ∧
      ‖H s h r u - (quantum s h r (k,σ) : ℂ) • u.val‖ ≤ d * ‖u.val‖ := by
  have c : Continuous (fun y => quantum s h r (y,σ)) := by
    unfold quantum frequency q
    fun_prop
  obtain ⟨ε,he,Hε⟩ := Metric.mem_nhds_iff.mp (inter_mem (interior r hk hl)
    (inter_mem (Metric.ball_mem_nhds k hd) (c.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hd))))
  obtain ⟨p,f⟩ := window_measure r he (fun _ hv => (Hε hv).1) σ
  have m : MeasurableSet (window k σ ε) :=
    Metric.isOpen_ball.measurableSet.prod (measurableSet_singleton _)
  have b (z) (hz : z ∈ window k σ ε) : |quantum s h r z - quantum s h r (k,σ)| ≤ d := by
    rcases z with ⟨y,τ⟩
    obtain rfl : τ = σ := hz.2
    rw [← Real.dist_eq]
    exact (Metric.mem_ball.mp (Hε hz.1).2.2).le
  obtain ⟨u,hu,loc,err⟩ := packet (modes s r) (measured r s h) m p f hd b
  refine ⟨u,hu,?_,err⟩
  filter_upwards [loc] with z hz hn
  obtain ⟨v,hv,hz⟩ := hz hn
  exact ⟨v,⟨(Hε hv.1).2.1,hv.2⟩,hz⟩

end
end Theory.TensorWaves
