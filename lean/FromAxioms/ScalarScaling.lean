import FromAxioms.ScalarPatches

/-!
# Radial point splitting in a regular scalar patch

Choose any two radial displacements whose difference is timelike.
The squared interval supplies the two powers of scale. In the boundary
value of the logarithm, the ordering is fixed for every positive scale.
The same probes that measure the regular remainder give the point limit.
-/
namespace FromAxioms.ScalarScaling
noncomputable section
open Filter Topology SchwarzschildPackets ScalarPatches
open KruskalRadius (Plane region)
open scoped Real ContDiff

def base : Event := (0,axis)
theorem physical_base : physical base := ⟨by simp [base,region],unit_axis⟩

def pair (X Y : Plane) (ε : ℝ) := (center base X ε, center base Y ε)

theorem origin (X Y : Plane) : pair X Y 0 = (base,base) := by
  simp [pair,center]

theorem smooth (X Y : Plane) : ContDiff ℝ ∞ (pair X Y) := by
  unfold pair center
  fun_prop

theorem same_order (X Y : Plane) {ε : ℝ} (he : 0 < ε) :
    direction (pair X Y ε) = direction (pair X Y 1) := by
  have at_scale (A : Plane) (s : ℝ) : time (center base A s) = s*(A.1 + A.2) := by
    simp [center,time,base,mul_add]
  simp [direction,pair,at_scale,mul_lt_mul_iff_right₀ he]

variable {R : ℝ} (L : Lens R base) (X Y : Plane)
def value (ε : ℝ) := pole L (pair X Y ε) + L.H (pair X Y ε)
def interval (R : ℝ) (X Y : Plane) := KruskalMetric.line R 0 (Y-X) 0

theorem timelike (neg : interval R X Y < 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), L.σ (pair X Y ε) < 0 := by
  obtain ⟨d,hd,e⟩ := L.radial X Y
  have hi : ContinuousAt (fun ε => interval R X Y + ε*d ε) 0 :=
    continuousAt_const.add (continuousAt_id.mul hd.continuousAt)
  have q : ∀ᶠ ε in 𝓝 (0:ℝ), interval R X Y + ε*d ε < 0 :=
    hi.eventually (gt_mem_nhds (by simpa using neg))
  filter_upwards [q.filter_mono nhdsWithin_le_nhds,e.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε s eq he
  rw [pair,eq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos he) s

theorem shape (ne : interval R X Y ≠ 0) :
    ∃ u v h d : ℝ → ℂ,
    ContDiffAt ℝ ∞ u 0 ∧ ContDiffAt ℝ ∞ v 0 ∧ ContDiffAt ℝ ∞ h 0 ∧ ContDiffAt ℝ ∞ d 0 ∧
    u 0 = 1 ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      value L X Y ε = u ε / (4 * (π:ℂ)^2 * ε^2 *
        ((interval R X Y : ℂ) + ε * d ε)) + Real.log ε * v ε + h ε := by
  obtain ⟨d,hd,e⟩ := L.radial X Y
  let s := interval R X Y
  let D (r : ℝ) := s + r * d r
  have hd' : ContDiffAt ℝ ∞ D 0 := contDiffAt_const.add (contDiffAt_id.mul hd)
  have hn : D 0 ≠ 0 := by simpa [D,s] using ne
  have q : ∀ᶠ ε in 𝓝 (0:ℝ), D ε ≠ 0 := hd'.continuousAt.eventually_ne hn
  have b : base ∈ L.box := mem_of_mem_nhds L.around
  have h : pair X Y 0 = (base,base) := origin X Y
  obtain ⟨_,hu,hv,hh⟩ := L.shape _ b _ b
  rw [← h] at hu hv hh
  have cv := hv.comp 0 (smooth X Y).contDiffAt
  have ch := hh.comp 0 (smooth X Y).contDiffAt
  let A : ℂ := Complex.I * π * direction (pair X Y 1)
  have hl : ContDiffAt ℝ ∞ (fun r => (Real.log (D r) : ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (hd'.log hn)
  refine ⟨L.U ∘ pair X Y,(fun r => 2 * L.V (pair X Y r)),
    (fun r => (Real.log (D r) + A) * L.V (pair X Y r) + L.H (pair X Y r)),
    (fun r => (d r : ℂ)),hu.comp 0 (smooth X Y).contDiffAt,
    contDiffAt_const.mul cv,((hl.add contDiffAt_const).mul cv).add ch,
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hd,?_,?_⟩
  · rw [Function.comp_apply,h]
    exact (L.diagonal _ b physical_base).2
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, q.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε eq nz he
  have hp : 0 < ε := he
  have E : L.σ (pair X Y ε) = ε^2 * D ε := eq
  rw [value,pole,E,same_order X Y hp,Real.log_mul (pow_ne_zero 2 hp.ne') nz,Real.log_pow]
  simp only [D,s,A,Function.comp_apply]
  push_cast
  ring

theorem samples {C : Test → Test → ℂ} (h : regular L C)
    (neg : interval R X Y < 0) (hx : X ∈ right) (hy : Y ∈ right) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f g : ℕ → exterior,
      (∀ n, site (f n) ⊆ Metric.closedBall (ε • X) (size n)) ∧
      (∀ n, site (g n) ⊆ Metric.closedBall (ε • Y) (size n)) ∧
      Tendsto (fun n => C (f n) (g n)) atTop (𝓝 (value L X Y ε)) := by
  have near (A : Plane) : ∀ᶠ ε in 𝓝 (0:ℝ), center base A ε ∈ L.box := by
    have tend : ContinuousAt (center base A) 0 := by unfold center; fun_prop
    exact tend.preimage_mem_nhds (by simpa [center] using L.around)
  filter_upwards [timelike L X Y neg,(near X).filter_mono nhdsWithin_le_nhds,
    (near Y).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε ss p q he
  have place (A : Plane) (ha : A ∈ right) : (center base A ε).1 ∈ right := by
    change (0:Plane) + ε • A ∈ right
    rw [zero_add]
    exact ⟨mul_neg_of_pos_of_neg he ha.1,mul_pos he ha.2⟩
  obtain ⟨f,g,hf,hg,lim⟩ := h.2 _ p ⟨L.within p,unit_axis⟩ _ q ⟨L.within q,unit_axis⟩ ss
  refine ⟨fun n => ⟨f n,(hf n).2.2.2 (place X hx)⟩,
    fun n => ⟨g n,(hg n).2.2.2 (place Y hy)⟩,?_,?_,lim⟩
  · intro n
    simpa [base,center] using placement (hf n)
  intro n
  simpa [base,center] using placement (hg n)

end
end FromAxioms.ScalarScaling
