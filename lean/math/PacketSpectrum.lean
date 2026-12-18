import math.KillingReadings
import math.SpectralCharacters
import math.MeasurableGain

/-!
# Stationary Gaussian kernels from packet amplitudes

Frequency is the first coordinate. The second coordinate labels modes
of equal frequency. The measure may have atoms and continuous parts.
At each resolution the same amplitude transform is used in both slots.
-/
namespace Theory.KillingReadings
noncomputable section
open MeasureTheory SpectralCharacters Filter Topology
open scoped ComplexOrder ComplexConjugate InnerProductSpace

abbrev Modes := ℝ × ℝ
abbrev Packet (μ : Measure Modes) := Lp ℂ 2 μ
def frequency : StrongDual ℝ Modes := ContinuousLinearMap.fst ℝ ℝ ℝ

variable {μ : Measure Modes} {F R : Type*} [AddCommGroup F] [Module ℝ F]

/-- The Gram matrix is positive even for an infinite family of packets. -/
theorem packet_gram {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : I → E) : (Matrix.of fun i j => ⟪a i,a j⟫_ℂ).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun i j => inner_conj_symm _ _,fun c => ?_⟩
  let x := c.sum fun i z => z • a i
  have h : (0:ℂ) ≤ ⟪x,x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    positivity
  unfold x at h
  simp only [Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    Matrix.of_apply,starRingEnd_apply,mul_assoc,Finset.mul_sum] at h ⊢
  rw [Finset.sum_comm] at h
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

theorem continuous_packet (a b : Packet μ) :
    Continuous fun t : ℝ => ⟪a,rotate (t • frequency) b⟫_ℂ := by
  let v (x : Modes) := ⟪a x,b x⟫_ℂ
  have vi : Integrable v μ := L2.integrable_inner _ _
  have eq (t : ℝ) : ⟪a,rotate (t • frequency) b⟫_ℂ =
      ∫ x, e (t • frequency) x * v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rotate_ae (t • frequency) b] with p hp
    rw [hp,← smul_eq_mul,inner_smul_right]
  simp_rw [eq]
  refine continuous_of_dominated (bound := fun x => ‖v x‖)
    (fun t => (continuous_e _).aestronglyMeasurable.mul vi.aestronglyMeasurable)
    (fun t => ae_of_all _ fun x => ?_) vi.norm (ae_of_all _ fun x => ?_)
  · rw [norm_mul,SpectralCharacters.unit,one_mul]
  · simp only [e,smul_apply,smul_eq_mul]
    fun_prop

variable {D : Lab F R}

/-- A phase applied to both packets cancels, while the same measurement
with a shift in only one slot varies continuously. The diagonal reading
of an equation pulse is enough to kill its entire row. -/
theorem packet_level (n : ℕ) (a : F → Packet μ)
    (gram : ∀ f g, D.level n f g = ⟪a f,a g⟫_ℂ)
    (phase : ∀ t f, a (D.shift t f) = rotate (t • frequency) (a f))
    (silent : ∀ r, D.level n (D.equation r) (D.equation r) = 0)
    (scan : ∀ f g, Measurable fun t : ℝ => D.level n (t • f) g) :
    (Matrix.of fun f g => D.level n f g).PosSemidef ∧
    (∀ (t : ℝ) f g, D.level n (t • f) g = t • D.level n f g) ∧
    (∀ r f, D.level n (D.equation r) f = 0) ∧
    (∀ t f g, D.level n (D.shift t f) (D.shift t g) = D.level n f g) ∧
    ∀ f g, Continuous (fun t => D.level n f (D.shift t g)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [gram] using (packet_gram a)
  · intro t f g
    exact MeasurableGain.scale_of_measurable (fun u => D.level n u g)
      (fun x y => by simp) (fun x => scan x g) t f
  · intro r f
    have h := silent r
    rw [gram,inner_self_eq_zero] at h
    rw [gram,h,inner_zero_left]
  · intro t f g
    rw [gram,gram,phase,phase,LinearIsometry.inner_map_map]
  · intro f g
    simp_rw [gram,phase]
    exact continuous_packet _ _

/-- The limiting Weyl kernel inherits the finite-resolution identities. -/
theorem kernel_of_packets (flow : Shifts D)
    (levels : ∀ n, ∃ (ν : Measure Modes) (a : F → Packet ν),
      (∀ f g, D.level n f g = ⟪a f,a g⟫_ℂ) ∧
      ∀ t f, a (D.shift t f) = rotate (t • frequency) (a f))
    (silent : ∀ n r, D.level n (D.equation r) (D.equation r) = 0)
    (scan : ∀ n f g, Measurable fun t : ℝ => D.level n (t • f) g)
    (controlled : ∀ f g, TendstoLocallyUniformly (fun n t => D.level n f (D.shift t g))
      (fun t => entry D f (D.shift t g)) atTop)
    (half : ∀ f g : D.outside, HorizonModes.Expansion (fun t => entry D f (D.shift t g))) :
    Kernel D := by
  choose ν a gram phase using levels
  have law (n : ℕ) := packet_level n (a n) (gram n) (phase n) (silent n) (scan n)
  have cont (n : ℕ) := (law n).2.2.2.2
  have lim (f g : F) := limit_of_shifts flow.origin f g (fun n => cont n f g) (controlled f g)
  refine ⟨flow,lim,GaussianReadings.pointwise_limit _ (fun n => (law n).1) lim,?_,?_,?_,?_,?_⟩
  · intro r f g
    apply tendsto_nhds_unique (lim _ _)
    simp_rw [show ∀ n, D.level n (r • f) g = r • D.level n f g from fun n => (law n).2.1 r f g]
    exact (lim f g).const_smul r
  · intro r f
    apply tendsto_nhds_unique (lim _ _)
    simp_rw [show ∀ n, D.level n (D.equation r) f = 0 from fun n => (law n).2.2.1 r f]
    exact tendsto_const_nhds
  · intro t f g
    apply tendsto_nhds_unique (lim _ _)
    simp_rw [show ∀ n, D.level n (D.shift t f) (D.shift t g) = D.level n f g from
      fun n => (law n).2.2.2.1 t f g]
    exact lim f g
  · exact fun f g => (controlled f g).continuous (Frequently.of_forall fun n => cont n f g)
  · exact fun f g => HorizonModes.boundary (half f g)

end
end Theory.KillingReadings
