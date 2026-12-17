import FromAxioms.WilsonDyadic
import FromAxioms.WilsonTube

/-!
# Ordered Euclidean increments in a mixture of phases

A separate mean square bound for each configuration implies a single
full-measure set of phases on which a fixed energy test vanishes at
*every* configuration. The filter is continuous in the configuration
because the bounds on waves are uniform at fixed minimum spacing.
Separability then permits a countable intersection. No regularity in
the phase is needed for complex times.
-/

set_option autoImplicit false

namespace FromAxioms.WilsonReplica
open MeasureTheory Set Filter Complex WilsonFrequency WilsonTube WilsonDyadic
open scoped Topology FourierTransform SchwartzMap
noncomputable section

variable {n : ℕ} {v y : Fin n → ℝ} {τ : ℝ}

def tracePath (y v : Fin n → ℝ) (s : ℝ) (i : Fin n) :=
  ((y i + s*v i : ℝ):ℂ)*I

theorem trace_order (hy : StrictMono y) (hv : Monotone v) {s : ℝ} (hs : 0 ≤ s) :
    tracePath y v s ∈ tube n := by
  intro i j hij
  simp only [tracePath,mul_I_im,ofReal_re]
  exact add_lt_add_of_lt_of_le (hy hij) (mul_le_mul_of_nonneg_left (hv hij.le) hs)

theorem trace_lipschitz {W : (Fin n → ℂ) → ℂ} (d : DifferentiableOn ℂ W (tube n))
    (b : BoundedSlices W) (hy : StrictMono y) (hv : Monotone v) (ht : 0 < τ) :
    LipschitzOrbit fun t => W (tracePath y v (τ*t)) := by
  let x := fun i => τ * v i
  obtain ⟨δ,hd,r,hr,k⟩ := near_order x y hy
  obtain ⟨A,hA⟩ := b δ hd
  have a (z : ℂ) (hz : -r < z.re) :
      spaced δ (fun i => (pencil x y 0 z 0 i).im) := by
    simp_rw [pencil_height]
    rcases le_total 0 z.re with h|h
    · have h0 : spaced δ y := by simpa using k 0 (by simpa using hr)
      intro i j hij
      have l : x i ≤ x j := mul_le_mul_of_nonneg_left (hv hij.le) ht.le
      linarith [h0 i j hij,mul_le_mul_of_nonneg_left l h]
    · exact k _ (abs_lt.mpr ⟨hz,h.trans_lt hr⟩)
  have e (t : ℝ) : tracePath y v (τ*t) = pencil x y 0 t 0 := by
    funext i
    simp [pencil,x,tracePath]
    ring
  simp_rw [e]
  refine lipschitz_of_strip (f := fun z => W (pencil x y 0 z 0)) (A := A)
    hr ?_ (fun z hz => hA _ (a z hz))
  intro z hz
  apply DifferentiableAt.comp z (d.differentiableAt ((tube_open n).mem_nhds
    (show pencil x y 0 z 0 ∈ tube n from spaced_strict hd.1 (a z hz))))
  exact differentiableAt_pi.mpr fun i => by unfold pencil; fun_prop

section
theorem simultaneous {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [TopologicalSpace Y] [SecondCountableTopology Y] {D : Set Y} {f : X → Y → ℂ}
    (c : ∀ x, ContinuousOn (f x) D) (a : ∀ y ∈ D, ∀ᵐ x ∂μ, f x y = 0) :
    ∀ᵐ x ∂μ, ∀ y ∈ D, f x y = 0 := by
  obtain ⟨S,hs,b⟩ := TopologicalSpace.exists_countable_dense D
  have e : ∀ᵐ x ∂μ, ∀ y ∈ S, f x y.val = 0 :=
    (ae_ball_iff hs).mpr fun y _ => a y.val y.property
  filter_upwards [e] with x hx y hy
  have cl : IsClosed {z : D | f x z.val = 0} :=
    isClosed_eq (c x).domRestrict continuous_const
  exact closure_minimal (show S ⊆ {z : D | f x z.val = 0} from fun z hz => hx z hz)
    cl (b ⟨y,hy⟩)

variable {U : Type*} [TopologicalSpace U] {W : (Fin n → ℂ) → U → ℂ}

/-- Regularity of one wave, with its spatial parameters left arbitrary.
The separated-slice bound may vary from one phase to the next. -/
structure Regular (W : (Fin n → ℂ) → U → ℂ) : Prop where
  joint : ContinuousOn (Function.uncurry W) (tube n ×ˢ univ)
  analytic : ∀ u, DifferentiableOn ℂ (fun z => W z u) (tube n)
  bounded : ∀ δ ∈ Ioc (0:ℝ) 1, ∃ A : ℝ, ∀ u (z : Fin n → ℂ),
    spaced δ (fun i => (z i).im) → ‖W z u‖ ≤ A

theorem Regular.slices (a : Regular W) (u : U) :
    BoundedSlices (fun z => W z u) := by
  intro δ hd
  obtain ⟨A,hA⟩ := a.bounded δ hd
  exact ⟨A,hA u⟩

def heights (n : ℕ) (U : Type*) : Set ((Fin n → ℝ) × U) := {w | StrictMono w.1}

theorem height_neighborhood {w : (Fin n → ℝ) × U} (hw : w ∈ heights n U) :
    ∃ δ ∈ Ioc (0:ℝ) 1, {p : (Fin n → ℝ) × U | spaced δ p.1} ∈ 𝓝 w := by
  obtain ⟨δ,d,r,hr,b⟩ := near_order 0 w.1 hw
  have s : spaced δ w.1 := by simpa using b 0 (by simpa using hr)
  refine ⟨δ/2,⟨half_pos d.1,(half_lt_self d.1).le.trans d.2⟩,?_⟩
  change ∀ᶠ p : (Fin n → ℝ) × U in 𝓝 w, ∀ i j, i < j → δ/2 ≤ p.1 j - p.1 i
  simp only [eventually_all]
  intro i j hij
  have c : Continuous (fun p : (Fin n → ℝ) × U => p.1 j - p.1 i) := by fun_prop
  exact c.continuousAt.eventually (le_mem_nhds ((half_lt_self d.1).trans_le (s i j hij)))

end

section
variable {U : Type*} [TopologicalSpace U] [SecondCountableTopology U]
  {W : (Fin n → ℂ) → U → ℂ}

def bandTest (W : (Fin n → ℂ) → U → ℂ) (v : Fin n → ℝ)
    (φ : 𝓢(ℝ,ℂ)) (p : (Fin n → ℝ) × U) := ∫ t : ℝ, φ t * W (line p.1 v t) p.2

theorem bandTest_continuous (a : Regular W) (v : Fin n → ℝ) (φ : 𝓢(ℝ,ℂ)) :
    ContinuousOn (bandTest W v φ) (heights n U) := by
  intro w hw
  obtain ⟨δ,d,b⟩ := height_neighborhood hw
  let S := {p : (Fin n → ℝ) × U | spaced δ p.1}
  obtain ⟨A,hA⟩ := a.bounded δ d
  have s (p : (Fin n → ℝ) × U) (hp : p ∈ S) (t : ℝ) :
      spaced δ (fun i => (line p.1 v t i).im) := by
    simpa [line] using (show spaced δ p.1 from hp)
  have i (p : (Fin n → ℝ) × U) (hp : p ∈ S) (t : ℝ) :
      (line p.1 v t,p.2) ∈ tube n ×ˢ (univ : Set U) :=
    ⟨spaced_strict d.1 (s p hp t),mem_univ _⟩
  have j : ContinuousOn (bandTest W v φ) S := by
    unfold bandTest
    refine continuousOn_of_dominated (μ := (volume : Measure ℝ)) (s := S)
      (bound := fun t : ℝ => ‖φ t‖*A)
      (F := fun (p : (Fin n → ℝ) × U) (t : ℝ) => φ t * W (line p.1 v t) p.2)
      (fun p hp => ?_) (fun p hp => ae_of_all _ fun t => ?_)
      (φ.integrable.norm.mul_const A) (ae_of_all _ fun t => ?_)
    · have c : Continuous (fun t : ℝ => (line p.1 v t,p.2)) := by
        unfold line
        fun_prop
      exact (φ.continuous.mul (a.joint.comp_continuous c (i p hp))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hA _ _ (s p hp t)) (norm_nonneg _)
    · have c : Continuous (fun p : (Fin n → ℝ) × U => (line p.1 v t,p.2)) := by
        unfold line
        fun_prop
      exact continuousOn_const.mul (a.joint.comp c.continuousOn (fun p hp => i p hp t))
  exact (j.continuousAt b).continuousWithinAt

end

section
variable {U X : Type*} [TopologicalSpace U] [SecondCountableTopology U]
  [MeasurableSpace X] {μ : Measure X} {V : X → (Fin n → ℂ) → U → ℂ}

def GridEstimate (μ : Measure X) (V : X → (Fin n → ℂ) → U → ℂ)
    (v : Fin n → ℝ) (τ : ℝ) : Prop :=
  ∀ y : Fin n → ℝ, StrictMono y → ∀ u,
    MeanSquare μ (fun i t => V i (tracePath y v (τ*t)) u)

theorem ae_band (a : ∀ i, Regular (V i)) (hv : Monotone v) (ht : 0 < τ)
    (j : ∀ y : Fin n → ℝ, StrictMono y → ∀ u,
      ∀ m k, Integrable (fun i => Increment (fun t => V i (tracePath y v (τ*t)) u) m k ^ 2) μ)
    (b : GridEstimate μ V v τ) {ψ : 𝓢(ℝ,ℂ)} (h : InWindow (rate τ) ψ) :
    ∀ᵐ i ∂μ, ∀ p ∈ heights n U, bandTest (V i) v (𝓕 ψ) p = 0 := by
  refine simultaneous (fun i => bandTest_continuous (a i) v (𝓕 ψ)) ?_
  rintro ⟨y,u⟩ hy
  have e := scaled (F := fun i s => V i (tracePath y v s) u) ht
    (fun i => trace_lipschitz ((a i).analytic u) ((a i).slices u) hy hv ht)
    (j y hy u) (b y hy u)
  filter_upwards [e] with i hi
  exact point_filter ((a i).analytic u) ((a i).slices u) (rate_pos ht) hv h y hy hi

/-- Outside a *single* null set, the cancellation is simultaneous in
every spatial configuration, height and real offset. This argument
does not require continuity of complex-time waves in the phase. -/
theorem ae_tube (a : ∀ i, Regular (V i)) (hv : Monotone v) (ht : 0 < τ)
    (j : ∀ y : Fin n → ℝ, StrictMono y → ∀ u,
      ∀ m k, Integrable (fun i => Increment (fun t => V i (tracePath y v (τ*t)) u) m k ^ 2) μ)
    (b : GridEstimate μ V v τ) {ψ : 𝓢(ℝ,ℂ)} (h : InWindow (rate τ) ψ) :
    ∀ᵐ i ∂μ, ∀ u (x y : Fin n → ℝ), StrictMono y →
      (∫ t : ℝ, 𝓕 ψ t * V i (fun j => ((x j + t*v j : ℝ):ℂ) + (y j:ℂ)*I) u) = 0 := by
  filter_upwards [ae_band a hv ht j b h] with i hi u x y hy
  exact propagate ((a i).analytic u) ((a i).slices u)
    (fun z hz => hi (z,u) hz) x y hy

end

end
end FromAxioms.WilsonReplica
