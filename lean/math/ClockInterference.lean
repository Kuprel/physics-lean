import math.HilbertClocks
import math.OrbitReading

/-!
# Comparing two times with one interference measurement

The origin is arbitrary. Invariance of the two-time overlap under a
common shift gives both a unitary change of labels and the composition
law in elapsed time. At this stage no regularity in time is assumed.
-/
namespace Theory.HilbertClocks
noncomputable section
open InterferenceReadout Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : ℝ → Equiv.Perm E}

def kernel (D : ℝ → Equiv.Perm E) (a b : ℝ) (x y : E) : ℂ :=
  ⟪reset D a x, reset D b y⟫_ℂ

def Stationary (D : ℝ → Equiv.Perm E) : Prop :=
  ∀ a b s x y, kernel D (a+s) (b+s) x y = kernel D a b x y

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem reset_zero (D : ℝ → Equiv.Perm E) (x : E) : reset D 0 x = x := by
  simp [reset]

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
theorem move_from (D : ℝ → Equiv.Perm E) (a b : ℝ) (x : E) :
    move D a b (reset D a x) = reset D b x := by
  simp [move,reset]

theorem Stationary.inner (h : Stationary D) (t : ℝ) (x y : E) :
    ⟪reset D t x,reset D t y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simpa only [kernel,zero_add,reset_zero] using h 0 0 t x y

/-- Insert an arbitrary bra at time t. The tested ket at t+u must
coincide with the image at t of the ket at u. -/
theorem Stationary.add (h : Stationary D) (t u : ℝ) (y : E) :
    reset D (t+u) y = reset D t (reset D u y) := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨x,rfl⟩ := (reset D t).surjective z
  rw [h.inner,add_comm]
  simpa only [kernel,zero_add,reset_zero] using h 0 u t x y

theorem Stationary.relative (h : Stationary D) (a b : ℝ) (x : E) :
    move D a b x = reset D (b-a) x := by
  obtain ⟨y,rfl⟩ := (reset D a).surjective x
  rw [move_from,← h.add,sub_add_cancel]

theorem Stationary.translate (h : Stationary D) (a b s : ℝ) (x : E) :
    move D (a+s) (b+s) x = move D a b x := by
  rw [h.relative,h.relative,add_sub_add_right_eq_sub]

theorem stationary_iff : Stationary D ↔
    (∀ t x y, ⟪reset D t x, reset D t y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    ∀ a b s x y, dist (move D (a+s) (b+s) x) y = dist (move D a b x) y := by
  refine ⟨fun h => ⟨h.inner,fun a b s x y => by rw [h.translate]⟩,?_⟩
  rintro ⟨inner,shift⟩
  have move_eq (a b s : ℝ) (x : E) :
      move D (a+s) (b+s) x = move D a b x :=
    dist_eq_zero.mp ((shift a b s x (move D a b x)).trans (dist_self _))
  have act (a s : ℝ) (x : E) : reset D (a+s) x = reset D s (reset D a x) := by
    have t := move_eq 0 s a (reset D a x)
    rw [zero_add,move_from,add_comm] at t
    exact t
  intro a b s x y
  simp only [kernel,act a s,act b s,inner]

/-- The offset labels a setting, while the two outcomes form a
normalized probability distribution for every setting. -/
def overlapReadout (D : ℝ → Equiv.Perm E) (s : ℝ) (q : ℝ × ℝ × E × E × Fin 3) :
    Bool → ℝ :=
  read (kernel D (q.1+s) (q.2.1+s) q.2.2.1 q.2.2.2.1) q.2.2.2.2

theorem overlap_total (D : ℝ → Equiv.Perm E) (s q) :
    ∑ b, overlapReadout D s q b = 1 :=
  total _ _

theorem overlap_iff :
    (∀ s u q b, overlapReadout D s q b = overlapReadout D u q b) ↔ Stationary D := by
  constructor
  · intro h a b s x y
    apply one_outcome
    intro r
    simpa only [overlapReadout,add_zero] using h s 0 (a,b,x,y,r) false
  · intro h s u q b
    simp only [overlapReadout,h _ _ s,h _ _ u]

theorem Stationary.isometry (h : Stationary D) (t : ℝ) : Isometry (reset D t) :=
  (unitary _ (h.inner t)).isometry

theorem Stationary.measurable_iff [SecondCountableTopology E] (h : Stationary D)
    {p : ℕ → E} (hp : DenseRange p) :
    Measurable (OrbitReading.reading (fun t => reset D t) p) ↔
      ∀ x, Continuous (fun t => reset D t x) :=
  OrbitReading.measurable_iff h.isometry h.add hp

variable [SecondCountableTopology E]

/-- Select a countable dense set of initial states. With probability
2^(-n-1) use its n-th element and record a binary displacement test. -/
def clockReadout (D : ℝ → Equiv.Perm E) : ℝ → ℝ :=
  OrbitReading.reading (fun t => reset D t) (TopologicalSpace.denseSeq E)

omit [InnerProductSpace ℂ E] in
theorem clock_range (D : ℝ → Equiv.Perm E) (t : ℝ) : clockReadout D t ∈ Set.Icc (0:ℝ) 1 :=
  OrbitReading.contrast_range _ _

/-- One scalar function of time suffices, even in infinite dimension.
After stationarity it is measurable exactly when all orbits are continuous. -/
theorem clock_iff : Stationary D ∧ Measurable (clockReadout D) ↔ Conditions (reset D) := by
  constructor
  · rintro ⟨h,m⟩
    have cont := (h.measurable_iff (TopologicalSpace.denseRange_denseSeq E)).mp m
    refine ⟨h.inner,?_,?_,fun x => countable_samples (fun t => move (reset D) 0 t x)⟩
    · intro a b s x y
      rw [move_reset,move_reset,h.translate]
    · intro x y
      simp only [move_reset]
      exact ((cont x).dist continuous_const).measurable
  · intro h
    have same : Stationary D := stationary_iff.mpr ⟨h.overlap,by
      simpa only [move_reset] using h.compare⟩
    refine ⟨same,(same.measurable_iff (TopologicalSpace.denseRange_denseSeq E)).mpr ?_⟩
    intro x
    change Continuous (fun t => move D 0 t x)
    simpa only [evaluates,move_reset] using strong h x

/-- A unique self-adjoint Hamiltonian on the full differentiability
domain of the clock trajectory. -/
theorem generator_of_kernel [CompleteSpace E] (h : Stationary D)
    (m : Measurable (clockReadout D)) :
    ∃! H : E →ₗ.[ℂ] E, IsSelfAdjoint H ∧
      (∀ x : H.domain, ∀ t, HasDerivAt (fun s => move D 0 s x.val)
        (-Complex.I • move D 0 t (H x)) t) ∧
      ∀ x t, x ∈ H.domain ↔ DifferentiableAt ℝ (fun s => move D 0 s x) t := by
  simpa only [move_reset] using generator (clock_iff.mp ⟨h,m⟩)

/-- For stationary overlaps the scalar measurability test is exactly
equivalent to existence of the self-adjoint generator. For necessity,
differentiability is used only at zero on the dense domain. -/
theorem generator_iff [CompleteSpace E] (h : Stationary D) :
    Measurable (clockReadout D) ↔
    ∃! H : E →ₗ.[ℂ] E, IsSelfAdjoint H ∧
      (∀ x : H.domain, ∀ t, HasDerivAt (fun s => move D 0 s x.val)
        (-Complex.I • move D 0 t (H x)) t) ∧
      ∀ x t, x ∈ H.domain ↔ DifferentiableAt ℝ (fun s => move D 0 s x) t := by
  refine ⟨generator_of_kernel h, ?_⟩
  rintro ⟨H, ⟨self, eq, _⟩, _⟩
  apply (h.measurable_iff (TopologicalSpace.denseRange_denseSeq E)).mpr
  intro x
  refine (OrbitReading.uniform_of_dense h.isometry h.add
    self.dense_domain.denseRange_subtypeVal ?_ x).continuous
  intro y ε hε
  have near := Metric.tendsto_nhds.mp (eq y 0).continuousAt ε hε
  change ∀ᶠ t in 𝓝 (0:ℝ), dist (reset D t y.val) (reset D 0 y.val) < ε at near
  rw [reset_zero] at near
  exact near

end
end Theory.HilbertClocks
