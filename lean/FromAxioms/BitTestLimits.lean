import FromAxioms.SourceNode

/-!
# Exact tests in calibrated charts

A12 gives a sequence converging uniformly on actual preparations.
Closure in that sense suffices. It is stronger than A12 itself, even
when every preparation is normalized and the state space is compact.
-/
namespace FromAxioms.BitTestLimits
noncomputable section
open Set ModelOperations SourceNode Filter Topology

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    (O : Operations W)

def ClosedTests : Prop :=
  ∀ (e : Module.Dual ℝ W) (f : ℕ → Module.Dual ℝ W),
    MapsTo e O.states (Icc 0 1) → (∀ n, f n ∈ O.effects) →
    TendstoUniformlyOn (fun n => ⇑(f n)) e atTop O.states → e ∈ O.effects

theorem approximants (a12 : A12 O) (e : Module.Dual ℝ W) (valid : MapsTo e O.states (Icc 0 1)) :
    ∃ f : ℕ → Module.Dual ℝ W, (∀ n, f n ∈ O.effects) ∧
      TendstoUniformlyOn (fun n => ⇑(f n)) e atTop O.states := by
  obtain ⟨δ,_,hd,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf err using fun n => a12 e valid (δ n) (hd n)
  refine ⟨f,hf,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_comm,Real.dist_eq]
  exact (err n x hx).trans hn

theorem exact_iff (a12 : A12 O) :
    ClosedTests O ↔ ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) → e ∈ O.effects := by
  constructor
  · intro hc e hv
    obtain ⟨f,hf,lim⟩ := approximants O a12 e hv
    exact hc e f hv hf lim
  · exact fun complete e _ hv _ _ => complete e hv

def homogenize (C : W →ₗ[ℝ] ℝ × V) (e : V →ᵃ[ℝ] ℝ) : Module.Dual ℝ W :=
  e.linear.comp ((LinearMap.snd ℝ ℝ V).comp C) +
    ((LinearMap.fst ℝ ℝ V).comp C).smulRight (e 0)

theorem evaluate (C : W →ₗ[ℝ] ℝ × V) (e : V →ᵃ[ℝ] ℝ)
    {x : W} {v : V} (hx : C x = (1,v)) : homogenize C e x = e v := by
  change e.linear (C x).2 + (C x).1 • e 0 = _
  rw [hx,show (1,v).1 = (1:ℝ) by rfl,one_smul]
  exact (congrFun e.decomp v).symm

/-- An affine rule on the reduced coordinates is realized by a single
available test in the original laboratory, including its constant term. -/
theorem affine (a12 : A12 O) (closed : ClosedTests O) (C : W →ₗ[ℝ] ℝ × V)
    (S : Set V) (cal : C '' O.states = (fun v => ((1:ℝ),v)) '' S)
    (e : V →ᵃ[ℝ] ℝ) (valid : MapsTo e S (Icc 0 1)) :
    homogenize C e ∈ O.effects ∧ ∀ v ∈ S,
      ∃ x ∈ O.states, C x = (1,v) ∧ homogenize C e x = e v := by
  constructor
  · apply (exact_iff O a12).mp closed
    intro x hx
    obtain ⟨v,hv,he⟩ := cal.subset (mem_image_of_mem C hx)
    rw [evaluate C e he.symm]
    exact valid hv
  · intro v hv
    obtain ⟨x,hx,he⟩ := cal.symm.subset (mem_image_of_mem _ hv)
    exact ⟨x,hx,he,evaluate C e he⟩

section Missing
variable (K : Set W) (x : W)

/-- Remove tests with probability exactly one half on one preparation.
The certain and impossible tests remain available. -/
def punctured : Operations W where
  states := K
  changes := ⊥
  effects := {f | MapsTo f K (Icc 0 1) ∧ f x ≠ 1/2}
  onto := by
    intro f hf
    rw [Submonoid.mem_bot] at hf
    subst f
    exact image_id _
  valid := fun _ h => h.1

theorem still_dense : A12 (punctured K x) := by
  intro e valid ε hε
  by_cases h : e x = 1/2
  · let d := min (ε/2) (1/2)
    have hd : 0 < d := lt_min (by linarith) (by norm_num)
    have small : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have bd : d ≤ 1/2 := min_le_right _ _
    have pos : 0 ≤ 1-d := by linarith
    refine ⟨(1-d) • e,⟨?_,?_⟩,?_⟩
    · intro y hy
      obtain ⟨lo,hi⟩ := valid hy
      change (1-d) * e y ∈ Icc (0:ℝ) 1
      exact ⟨mul_nonneg pos lo,(mul_le_of_le_one_right pos hi).trans (by linarith)⟩
    · change (1-d) * e x ≠ 1/2
      rw [h]
      linarith
    · intro y hy
      obtain ⟨lo,hi⟩ := valid hy
      change |(1-d) * e y - e y| < ε
      rw [show (1-d) * e y - e y = -(d * e y) by ring,abs_neg,
        abs_of_nonneg (mul_nonneg hd.le lo)]
      exact (mul_le_of_le_one_right hd.le hi).trans_lt small
  · exact ⟨e,⟨valid,h⟩,fun _ _ => by simpa⟩

theorem missing_half (hx : x ∈ K) (unit : Module.Dual ℝ W) (hu : ∀ y ∈ K, unit y = 1) :
    A12 (punctured K x) ∧ ¬ ClosedTests (punctured K x) := by
  refine ⟨still_dense K x,fun hc => ?_⟩
  have hv : MapsTo (⇑((1/2:ℝ) • unit)) K (Icc 0 1) := by
    intro y hy
    simp only [LinearMap.smul_apply,smul_eq_mul,hu y hy,mem_Icc]
    norm_num
  have bad := ((exact_iff _ (still_dense K x)).mp hc _ hv).2
  exact bad (by simp [hu x hx])

end Missing

end
end FromAxioms.BitTestLimits
