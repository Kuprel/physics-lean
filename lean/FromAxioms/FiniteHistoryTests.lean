import FromAxioms.HistoryEnergy

/-!
# From finite experimental energy tests to every common limit point

Assume that each history has a common time resolution across the
finite laboratories. At each fixed time scale allow a negative error
tending to zero in the measured energy inequality. Joint approximation
on finite sets then suffices to recover continuity and the exact
inequality at the limit. No convergence of the whole sequence is needed.
-/
namespace FromAxioms.FiniteHistoryTests
open Filter Set Metric IntervalEnergy HistoryEnergy LaboratoryLimit
  LaboratoryCluster LocalVacuum HistoryMotion HistorySpectrum
noncomputable section

section Approximation
variable {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ}

def joint (u : ℕ → ℝ → ℂ) (f : ℝ → ℂ) :=
  ∀ (K : Finset ℝ) (ε : ℝ), 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ∀ t ∈ K, dist (u k t) (f t) < ε

theorem continuous (he : UniformEquicontinuous u) (ha : joint u f) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hp
  have h : 0 < ε/3 := by linarith
  obtain ⟨δ,hd,hs⟩ := Metric.uniformEquicontinuous_iff.mp he _ h
  refine ⟨δ,hd,fun x y hxy => ?_⟩
  obtain ⟨k,_,hk⟩ := ha {x,y} _ h 0
  have hx := hk x (by simp)
  have hy := hk y (by simp)
  apply lt_of_le_of_lt (dist_triangle4_right (f x) (f y) (u k x) (u k y))
  rw [dist_comm (f x),dist_comm (f y)]
  linarith [hs x y hxy k]

theorem on_compact (he : UniformEquicontinuous u) (ha : joint u f)
    {K : Set ℝ} (hc : IsCompact K) {ε : ℝ} (hp : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, ∀ t ∈ K, dist (u k t) (f t) < ε := by
  have h : 0 < ε/3 := by linarith
  obtain ⟨δ,hd,hs⟩ := Metric.uniformEquicontinuous_iff.mp he _ h
  obtain ⟨ρ,hr,hf⟩ := Metric.uniformContinuous_iff.mp (continuous he ha) _ h
  obtain ⟨s,fin,cov⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded _ (lt_min hd hr)
  obtain ⟨k,hk,ok⟩ := ha fin.toFinset _ h N
  refine ⟨k,hk,fun t ht => ?_⟩
  obtain ⟨p,hm,htp⟩ := Set.mem_iUnion₂.mp (cov ht)
  have hp := lt_min_iff.mp (mem_ball.mp htp)
  apply lt_of_le_of_lt (dist_triangle4_right (u k t) (f t) (u k p) (f p))
  linarith [hs t p hp.1 k,hf hp.2,ok p (fin.mem_toFinset.mpr hm)]

/-- The allowable error can depend on the history and the time scale. -/
def lower (u : ℕ → ℝ → ℂ) := ∀ (n : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ k in atTop, -ε ≤ (∫ t in (0:ℝ)..delay n, u k t).im

theorem transfer (he : UniformEquicontinuous u) (ha : joint u f) (hl : lower u) :
    readings f := by
  intro n
  apply le_of_forall_pos_le_add
  intro ε hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl n _ (half_pos hp))
  obtain ⟨k,hk,ok⟩ := on_compact he ha (K := Set.uIcc 0 (delay n)) isCompact_uIcc (half_pos hp) N
  have bound : ‖(∫ t in (0:ℝ)..delay n, u k t) - ∫ t in (0:ℝ)..delay n, f t‖ ≤ ε/2 := by
    rw [← intervalIntegral.integral_sub ((he.uniformContinuous k).continuous.intervalIntegrable _ _)
      ((continuous he ha).continuous.intervalIntegrable _ _)]
    have times : |delay n - 0| ≤ 1 := by
      rw [sub_zero,delay,abs_of_nonneg (by positivity)]
      exact div_le_self one_pos.le (by simp)
    apply le_trans _ (mul_le_of_le_one_right (half_pos hp).le times)
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [← dist_eq_norm]
      exact (ok t (Set.uIoc_subset_uIcc ht)).le
  have hle := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans bound)
  rw [Complex.sub_im] at hle
  linarith [hN k hk]

end Approximation

open QubitFromModel QuantumConsequences QuantumTheory LabInterference HistoryStatistics
variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)
  {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {X : Set V} {M : Model ρ X systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A)

/-- All comparisons are made at finite register sizes. -/
def signal (d : ℝ × ℝ) (a : A) (k : ℕ) (t : ℝ) :=
  average rules P (star a * shift B d t a) k

def run (d : ℝ × ℝ) :=
  ∀ a, UniformEquicontinuous (signal B rules P d a) ∧ lower (signal B rules P d a)

omit [StarModule ℂ A] in
theorem joint_samples (s : State A) (hs : approximable rules P s) (d : ℝ × ℝ) (a : A) :
    joint (signal B rules P d a) (correlation B s d a) := by
  classical
  intro K ε hp N
  let v := fun t => star a * shift B d t a
  obtain ⟨k,hk,ok⟩ := hs (K.image v) ε hp N
  exact ⟨k,hk,fun t ht => ok _ (Finset.mem_image_of_mem v ht)⟩

omit [StarModule ℂ A] in
theorem tests (s : State A) (hs : approximable rules P s) {d : ℝ × ℝ}
    (h : run B rules P d) : HistoryEnergy.tests B s d := by
  have close := joint_samples B rules P s hs d
  exact ⟨fun a => (Complex.continuous_re.comp
    (continuous (h a).1 (close a)).continuous).continuousAt,
    fun a => transfer (h a).1 (close a) (h a).2⟩

/-- MapID general-spin-statistics. All inputs for constructing the state
and the history translation spectra refer to the finite laboratories
and the history labels. The remaining component data and causal pulse
tests are explicit in Law. -/
theorem general_spin_statistics (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : generated A) (hc : compose B) (hu : uniform rules P B)
    (h₁ : run B rules P (1,0)) (h₂ : run B rules P (0,1)) :
    (∃ s : State A, approximable rules P s) ∧
    ∃ D : Port (ops 2), ∀ s : State A, approximable rules P s →
      ∃ T : Translates s B, Law B s T D E := by
  obtain ⟨ha,D,hd⟩ := HistoryEnergy.general_spin_statistics B rules P E h hc hu
  exact ⟨ha,D,fun s hs => hd s hs
    ⟨tests B rules P s hs h₁,tests B rules P s hs h₂⟩⟩

end
end FromAxioms.FiniteHistoryTests
