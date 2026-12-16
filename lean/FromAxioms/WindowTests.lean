import FromAxioms.FiniteHistoryTests
import FromAxioms.WindowLimits

/-!
# Single-component spectroscopy using finite laboratories

For a fixed small rapidity, increase the laboratory size before asking
for a smaller rapidity. The required precision need not hold uniformly
in the rapidity or the window. Use the same order of limits for the
calibration of the second moment of each source.
-/
namespace FromAxioms.WindowTests
open Filter Topology MeasureTheory LaboratoryLimit LaboratoryCluster LocalVacuum
  HistoryMotion HistorySpectrum WindowBoost WindowLimits LorentzSpectrum
  QubitFromModel QuantumConsequences QuantumTheory LabInterference
open scoped Classical
noncomputable section

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {X : Set V} {M : Model ρ X systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A)

theorem simultaneous (s : State A) (hs : approximable rules P s) :
    ∃ j : Finset A × ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ a,
      Tendsto (fun d => (average rules P a (j d)).re) atTop (𝓝 (s.mean a).re) := by
  classical
  choose j hj he using fun d : Finset A × ℕ =>
    hs d.1 (1/((d.2:ℝ)+1)) (by positivity) d.2
  have ht : Tendsto (fun d : Finset A × ℕ => d.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  refine ⟨j,tendsto_atTop_mono hj ht,fun a => (Complex.continuous_re.tendsto _).comp ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [eventually_ge_atTop (({a} : Finset A),0),
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht).eventually (gt_mem_nhds hp)]
    with d ha hd
  exact lt_trans (he d a (ha.1 (Finset.mem_singleton_self a))) hd

/-- Positive readouts at each lab size. Each fixed window is recorded
by a history up to vanishing error. -/
structure Counter where
  counts : ℕ → Readings
  record : Window → A
  close : ∀ g, Tendsto
    (fun k => counts k g - (average rules P (record g) k).re) atTop (𝓝 0)

variable {rules P} (D : Counter rules P) (s : State A) (hs : approximable rules P s)
  {a b : ℕ}

/-- A finite-difference test at the identity. -/
def slope (a b : ℕ) :=
  ∀ (g : Window) (ε : ℝ), 0 < ε → ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᶠ k in atTop,
    dist (t⁻¹ * (D.counts k (move t g) - D.counts k g))
      (((a:ℝ)-b) * D.counts k g) ≤ ε

def negative :=
  ∀ c v y z, 0 < c → v^2 + y^2 + z^2 < c^2 → ∀ g, dark c v y z g →
    Tendsto (fun k => D.counts k g) atTop (𝓝 0)

def tail :=
  ∃ (d : ℕ) (g : ℕ → Window) (C : ℝ), scan (weight d) g ∧
    ∀ n, ∀ᶠ k in atTop, D.counts k (g n) ≤ C

def calibrated (u : A) (f : Four → ℝ) :=
  ∃ g : ℕ → Window, scan f g ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      dist (D.counts k (g n)) (average rules P (star u * u) k).re ≤ ε

def value (g : Window) := (s.mean (D.record g)).re

include hs in
theorem convergence :
    ∃ j : Finset A × ℕ → ℕ, Tendsto j atTop atTop ∧
      (∀ g, Tendsto (fun d => D.counts (j d) g) atTop (𝓝 (value D s g))) ∧
      (∀ a, Tendsto (fun d => (average rules P a (j d)).re) atTop (𝓝 (s.mean a).re)) := by
  obtain ⟨j,hj,ha⟩ := simultaneous rules P s hs
  refine ⟨j,hj,fun g => ?_,ha⟩
  simpa only [value,Function.comp_def,sub_add_cancel,zero_add] using
    ((D.close g).comp hj).add (ha (D.record g))

def readings (hs : approximable rules P s) : Readings := by
  have h := (convergence D s hs).choose_spec.2.1
  refine PositiveLinearMap.mk₀
    { toFun := value D s
      map_add' := fun f g => tendsto_nhds_unique (h (f+g)) ?_
      map_smul' := fun c f => tendsto_nhds_unique (h (c • f)) ?_ } ?_
  · simp only [map_add]
    exact (h f).add (h g)
  · simp only [map_smul, RingHom.id_apply]
    exact (h f).const_smul c
  · intro f hf
    exact ge_of_tendsto (h f) (Eventually.of_forall fun d => (D.counts ((convergence D s hs).choose d)).map_nonneg hf)

include hs in
theorem local_response (h : slope D a b) : generator (readings D s hs) a b := by
  obtain ⟨j,hj,he,_⟩ := convergence D s hs
  intro g
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [h g _ (half_pos hp)] with t ht
  rw [zero_add,rest,smul_eq_mul]
  exact lt_of_le_of_lt (le_of_tendsto
    ((((he (move t g)).sub (he g)).const_mul t⁻¹).dist ((he g).const_mul ((a:ℝ)-b)))
    (hj.eventually ht)) (half_lt_self hp)

include hs in
theorem no_counts (h : negative D) : lower (readings D s hs) := by
  obtain ⟨j,hj,he,_⟩ := convergence D s hs
  intro c v y z hc hv g hg
  exact tendsto_nhds_unique (he g) ((h c v y z hc hv g hg).comp hj)

include hs in
theorem tempered (hn : negative D) (h : tail D) : growth (readings D s hs) := by
  obtain ⟨j,hj,he,_⟩ := convergence D s hs
  obtain ⟨d,g,C,hg,hc⟩ := h
  exact growth_of_scan _ (no_counts D s hs hn) hg (C := C)
    (fun n => le_of_tendsto (he (g n)) (hj.eventually (hc n)))

include hs in
theorem moment {u : A} {f : Four → ℝ} (h : calibrated D u f) :
    Integrable f (spectrum (readings D s hs)) ∧
      (s.mean (star u * u)).re = ∫ p, f p ∂spectrum (readings D s hs) := by
  obtain ⟨j,hj,he,ha⟩ := convergence D s hs
  obtain ⟨g,hg,hc⟩ := h
  apply recover _ hg
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [hc _ (half_pos hp)] with n hn
  exact lt_of_le_of_lt
    (le_of_tendsto ((he (g n)).dist (ha _)) (hj.eventually hn)) (half_lt_self hp)

open PulseStatistics FiniteHistoryTests

variable [StarModule ℂ A] [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)
  (rules : Rules M ops) (P : Samples ops A)

/-- Component labels, the Fourier calibration and experiments. No
infinite-volume measure, packet space or boost operator is specified. -/
structure Probes (n : ℕ) where
  adj : ι → ι
  conj : F → F
  reverse : ∀ i f, star (B.source i f) = B.source (adj i) (conj f)
  up : ι → ℕ
  down : ι → ℕ
  rank : ∀ i, ∃ k, up i + down i = n + 2*k
  counters : ι → Counter rules P
  near : ∀ i, slope (counters i) (up i) (down i)
  darkWindows : ∀ i, negative (counters i)
  bound : ∀ i, tail (counters i)
  fourier : F →ₗ[ℂ] Four → ℂ
  compare : ∀ i f, calibrated (counters i) (B.source i f) (fun p => ‖fourier f p‖^2)

variable {B rules P} {n : ℕ}

def components (Q : Probes B rules P n) (s : State A) (hs : approximable rules P s) :
    Components s B ℝ n where
  adj := Q.adj
  conj := Q.conj
  reverse := Q.reverse
  up := Q.up
  down := Q.down
  rank := Q.rank
  packets i := packets _ (local_response _ s hs (Q.near i))
    (no_counts _ s hs (Q.darkWindows i)) (tempered _ s hs (Q.darkWindows i) (Q.bound i))
  fourier := Q.fourier
  second i f := (moment _ s hs (Q.compare i f)).2
  finite i f := (moment _ s hs (Q.compare i f)).1

def field (Q : Probes B rules P n) (s : State A) (hs : approximable rules P s)
    (T : Translates s B) := ObserverSpectrum.field (multiplet s B T (components Q s hs))

variable (B rules P)

/-- MapID general-spin-statistics. All spectral and calibration tests
are about finite laboratories. Local control and the nonzero spacelike
test are still required on the resulting field domain. -/
theorem general_spin_statistics (h : generated A) (hc : HistorySpectrum.compose B)
    (hu : uniform rules P B) (h₁ : run B rules P (1,0)) (h₂ : run B rules P (0,1)) :
    (∃ s : State A, approximable rules P s) ∧
    ∃ D : Port (ops 2), ∀ (s : State A) (hs : approximable rules P s),
      ∃ T : Translates s B, ∀ (n : ℕ) (Q : Probes B rules P n),
        (∀ i x, 0 < x → Measure.map (change x) ((components Q s hs).packets i).μ =
          ENNReal.ofReal (x^(Q.up i)/x^(Q.down i)) • ((components Q s hs).packets i).μ) ∧
        ((∀ i, Q.adj (Q.adj i) = i) →
        (∀ i, Q.up (Q.adj i) = Q.up i) → (∀ i, Q.down (Q.adj i) = Q.down i) →
        (∃ i v, 0 < (s.mean (star (B.source i v) * B.source i v)).re ∧
          Nonempty (SpacetimeFields.Tests (field Q s hs T) i)) →
        ∀ U : Controls (field Q s hs T), no_disturbance (field Q s hs T) U D →
          ∀ i j f g, B.sep f g →
            (Even n → LocalVacuum.X s B i f * LocalVacuum.X s B j g =
              LocalVacuum.X s B j g * LocalVacuum.X s B i f) ∧
            (Odd n → LocalVacuum.X s B i f * LocalVacuum.X s B j g =
              -(LocalVacuum.X s B j g * LocalVacuum.X s B i f))) := by
  obtain ⟨ha,D,hd⟩ := FiniteHistoryTests.general_spin_statistics B rules P ℝ h hc hu h₁ h₂
  refine ⟨ha,D,fun s hs => ?_⟩
  obtain ⟨T,law⟩ := hd s hs
  exact ⟨T,fun n Q => ⟨fun i => WindowBoost.covariance _ (local_response _ s hs (Q.near i)),
    law n (components Q s hs)⟩⟩

end
end FromAxioms.WindowTests
