import math.OperationalProperties

/-!
# Exact tests in calibrated charts

Suppose we have one exact discriminator for each pair admitting arbitrarily
small error. This is weaker than full closure. Removing the constant
half test preserves every perfect discriminator and all approximations.
-/
namespace Theory.BitTestLimits
noncomputable section
open Set ModelOperations OperationalProperties Filter Topology

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    (O : Operations W)

def ClosedTests : Prop :=
  ∀ (e : Module.Dual ℝ W) (f : ℕ → Module.Dual ℝ W),
    MapsTo e O.states (Icc 0 1) → (∀ n, f n ∈ O.effects) →
    TendstoUniformlyOn (fun n => ⇑(f n)) e atTop O.states → e ∈ O.effects

theorem approximants (approx : Approximation O) (e : Module.Dual ℝ W) (valid : MapsTo e O.states (Icc 0 1)) :
    ∃ f : ℕ → Module.Dual ℝ W, (∀ n, f n ∈ O.effects) ∧
      TendstoUniformlyOn (fun n => ⇑(f n)) e atTop O.states := by
  obtain ⟨δ,_,hd,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf err using fun n => approx e valid (δ n) (hd n)
  refine ⟨f,hf,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_comm,Real.dist_eq]
  exact (err n x hx).trans hn

theorem exact_iff (approx : Approximation O) :
    ClosedTests O ↔ ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) → e ∈ O.effects := by
  constructor
  · intro hc e hv
    obtain ⟨f,hf,lim⟩ := approximants O approx e hv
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
theorem affine_of_approximation (approx : Approximation O) (closed : ClosedTests O) (C : W →ₗ[ℝ] ℝ × V)
    (S : Set V) (cal : C '' O.states = (fun v => ((1:ℝ),v)) '' S)
    (e : V →ᵃ[ℝ] ℝ) (valid : MapsTo e S (Icc 0 1)) :
    homogenize C e ∈ O.effects ∧ ∀ v ∈ S,
      ∃ x ∈ O.states, C x = (1,v) ∧ homogenize C e x = e v := by
  constructor
  · apply (exact_iff O approx).mp closed
    intro x hx
    obtain ⟨v,hv,he⟩ := cal.subset (mem_image_of_mem C hx)
    rw [evaluate C e he.symm]
    exact valid hv
  · intro v hv
    obtain ⟨x,hx,he⟩ := cal.symm.subset (mem_image_of_mem _ hv)
    exact ⟨x,hx,he,evaluate C e he⟩

/-- All *valid* rules have compact readings. Choose a basis in the
span of the preparations, then extend the functional off that span. -/
theorem valid_readings (K : Set W) :
    IsCompact ((fun e : Module.Dual ℝ W => fun x : K => e x.val) ''
      {e | MapsTo e K (Icc (0 : ℝ) 1)}) := by
  let P := Submodule.span ℝ K
  let a : K → P := fun x => ⟨x.val,Submodule.subset_span x.property⟩
  have spans : Submodule.span ℝ (range a) = ⊤ := by
    apply (P.span_range_subtype_eq_top_iff (s := (Subtype.val : K → W))
      (fun x => Submodule.subset_span x.property)).mpr
    rw [Subtype.range_coe]
  let B := Module.Basis.ofSpan spans.ge
  let C := B.constr (M' := ℝ) ℝ
  let S := {p | ∀ x : K, C p (a x) ∈ Icc (0:ℝ) 1}
  have cont (x : K) : Continuous fun p => C p (a x) := by
    simp only [C,Module.Basis.constr_apply,Finsupp.sum]
    apply continuous_finsetSum
    intro i _
    simp only [smul_eq_mul]
    exact continuous_const.mul (continuous_apply i)
  have closed : IsClosed S := by
    rw [show S = ⋂ x : K, (fun p => C p (a x)) ⁻¹' Icc (0:ℝ) 1 by ext; simp [S]]
    exact isClosed_iInter fun x => isClosed_Icc.preimage (cont x)
  have bound : S ⊆ {p | ∀ i, p i ∈ Icc (0:ℝ) 1} := by
    intro p hp i
    obtain ⟨x,hx⟩ := Module.Basis.ofSpan_subset spans.ge (mem_range_self i)
    have h := hp x
    rw [hx,show C p (B i) = p i from B.constr_basis ℝ p i] at h
    exact h
  have hc := (isCompact_pi_infinite fun _ => isCompact_Icc).of_isClosed_subset closed bound
  have image : (fun p => fun x : K => C p (a x)) '' S =
      (fun e : Module.Dual ℝ W => fun x : K => e x.val) ''
        {e | MapsTo e K (Icc (0 : ℝ) 1)} := by
    ext f
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨g,hg⟩ := (C p).exists_extend
      have eq (x : K) : g x.val = C p (a x) := DFunLike.congr_fun hg (a x)
      exact ⟨g,fun x hx => (eq ⟨x,hx⟩).symm ▸ hp ⟨x,hx⟩,funext eq⟩
    · rintro ⟨g,hg,rfl⟩
      refine ⟨C.symm (g.comp P.subtype),?_,?_⟩
      · intro x
        rw [C.apply_symm_apply]
        exact hg x.property
      · simp only [C.apply_symm_apply]
        rfl
  rw [← image]
  exact hc.image (continuous_pi cont)

/-- Whenever a valid linear rule separates a pair perfectly, it suffices
to realize those two values. The new test may differ elsewhere. -/
theorem attainment (sharp : ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) →
    ∀ x ∈ O.states, ∀ y ∈ O.states, e x = 0 → e y = 1 →
      ∃ g ∈ O.effects, g x = 0 ∧ g y = 1) :
    Attainment O := by
  intro x hx y hy near
  let score (f : O.states → ℝ) := f ⟨y,hy⟩ - f ⟨x,hx⟩
  have cont : Continuous score := (continuous_apply _).sub (continuous_apply _)
  obtain ⟨f,hf,_⟩ := near 1 one_pos
  obtain ⟨_,⟨g,hg,rfl⟩,best⟩ := (valid_readings O.states).exists_isMaxOn
    ⟨_,mem_image_of_mem _ (show MapsTo f O.states (Icc (0:ℝ) 1) from O.valid _ hf)⟩
    cont.continuousOn
  have sep : 1 ≤ g y - g x := by
    by_contra! lt
    obtain ⟨e,he,l,r⟩ := near ((1-(g y-g x))/2) (by linarith)
    have : e y - e x ≤ g y - g x := best ⟨e,O.valid _ he,rfl⟩
    linarith
  have zero : g x = 0 := by linarith [(hg hx).1,(hg hy).2]
  have one : g y = 1 := by linarith [(hg hy).2]
  exact sharp g hg x hx y hy zero one

theorem attainment_iff (approx : Approximation O) : Attainment O ↔
    ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) →
      ∀ x ∈ O.states, ∀ y ∈ O.states, e x = 0 → e y = 1 →
        ∃ g ∈ O.effects, g x = 0 ∧ g y = 1 :=
  ⟨fun h _ he _ hx _ hy => approx.distinguish h he hx hy,attainment O⟩

theorem complete_of_all_effects (full : ∀ e : Module.Dual ℝ W,
    MapsTo e O.states (Icc 0 1) → e ∈ O.effects) : Approximation O ∧ Attainment O :=
  ⟨fun e he _ h => ⟨e,full e he,fun _ _ => by simpa⟩,
    attainment O (fun e he _ _ _ _ h0 h1 => ⟨e,full e he,h0,h1⟩)⟩

section Missing
variable (K : Set W) (x : W)

/-- Omit only the constant half probability on the preparations.
The certain and impossible tests and every discriminator remain. -/
def punctured : Operations W where
  states := K
  changes := ⊥
  effects := {f | MapsTo f K (Icc 0 1) ∧ ∃ y ∈ K, f y ≠ 1/2}
  onto := by
    intro f hf
    rw [Submonoid.mem_bot] at hf
    subst f
    exact image_id _
  valid := fun _ h => h.1

theorem punctured_complete (hx : x ∈ K) : Approximation (punctured K) ∧ Attainment (punctured K) := by
  refine ⟨?_,attainment _ (fun e he y hy _ _ h0 h1 =>
    ⟨e,⟨he,y,hy,by rw [h0]; norm_num⟩,h0,h1⟩)⟩
  intro e valid ε hε
  by_cases h : e x = 1/2
  · let d := min (ε/2) (1/2)
    have hd : 0 < d := lt_min (by linarith) (by norm_num)
    have small : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have bd : d ≤ 1/2 := min_le_right _ _
    have pos : 0 ≤ 1-d := by linarith
    refine ⟨(1-d) • e,⟨?_,x,hx,?_⟩,?_⟩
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
  · exact ⟨e,⟨valid,x,hx,h⟩,fun _ _ => by simpa⟩

theorem punctured_not_closed (hx : x ∈ K) (unit : Module.Dual ℝ W) (hu : ∀ y ∈ K, unit y = 1) :
    ¬ ClosedTests (punctured K) := by
  intro hc
  have hv : MapsTo (⇑((1/2:ℝ) • unit)) K (Icc 0 1) := by
    intro y hy
    simp only [LinearMap.smul_apply,smul_eq_mul,hu y hy,mem_Icc]
    norm_num
  obtain ⟨y,hy,bad⟩ := ((exact_iff _ (punctured_complete K x hx).1).mp hc _ hv).2
  exact bad (by simp [hu y hy])
end Missing
end
end Theory.BitTestLimits
