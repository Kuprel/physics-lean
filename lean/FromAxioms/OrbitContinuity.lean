import FromAxioms.HaarOrbit

/-!
# Recovering a pointwise representative from almost-everywhere estimates

For a function on the spinor group, continuity of left translations in
essential supremum gives a unique continuous version. A single countable
intersection of conull sets suffices even though the original exceptional
sets may depend on the translation.
-/

namespace FromAxioms.OrbitContinuity
open Topology MeasureTheory Filter SpinFrame HaarOrbit
noncomputable section

variable {f : Spinor → ℝ}

theorem spread (mf : Measurable f) {ε : ℝ}
    (h : ∀ᶠ A : Spinor in 𝓝 1, ∀ᵐ g ∂haar, dist (f (A*g)) (f g) < ε) :
    ∃ U : Set Spinor, IsOpen U ∧ (1:Spinor) ∈ U ∧
      ∀ᵐ x ∂haar, ∀ᵐ y ∂haar, y*x⁻¹ ∈ U → dist (f y) (f x) < ε := by
  obtain ⟨U,hu,op,one⟩ := mem_nhds_iff.mp h
  refine ⟨U,op,one,?_⟩
  have me : MeasurableSet {z : Spinor × Spinor | z.1 ∈ U → dist (f (z.1*z.2)) (f z.2) < ε} :=
    (op.measurableSet.preimage measurable_fst).compl.union
      (measurableSet_lt ((mf.comp (measurable_fst.mul measurable_snd)).dist
        (mf.comp measurable_snd)) (measurable_const (a := ε))) |>.congr (by ext; simp [imp_iff_not_or])
  have q : ∀ᵐ x ∂haar, ∀ᵐ A ∂haar, A ∈ U → dist (f (A*x)) (f x) < ε := by
    apply (Measure.ae_ae_comm me).mp
    filter_upwards with A
    by_cases a : A ∈ U
    · filter_upwards [hu a] with x hx
      exact fun _ => hx
    · exact ae_of_all _ fun _ e => (a e).elim
  filter_upwards [q] with x hx
  filter_upwards [(quasiMeasurePreserving_mul_right haar x⁻¹).ae hx] with y hy
  simpa using hy

theorem version (mf : Measurable f)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ A : Spinor in 𝓝 1,
      ∀ᵐ g ∂haar, dist (f (A*g)) (f g) < ε) :
    ∃ u : Spinor → ℝ, Continuous u ∧ u =ᵐ[haar] f := by
  obtain ⟨r,_,pos,tend⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose U op one good using fun n => spread mf (h _ (pos n))
  let S := {x : Spinor | ∀ n, ∀ᵐ y ∂haar, y*x⁻¹ ∈ U n → dist (f y) (f x) < r n}
  have aeS : ∀ᵐ x ∂haar, x ∈ S := ae_all_iff.mpr good
  have dense : Dense S := haar.dense_of_ae aeS
  let v : S → ℝ := fun x => f x
  have osc (a : Spinor) (ε : ℝ) (he : 0 < ε) :
      ∃ V ∈ 𝓝 a, ∀ x y : S, x.val ∈ V → y.val ∈ V → dist (v x) (v y) < ε := by
    obtain ⟨n,hn⟩ := (tend.eventually (gt_mem_nhds (half_pos he))).exists
    refine ⟨{x | a*x⁻¹ ∈ U n}, ?_, ?_⟩
    · exact (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds
        ((op n).mem_nhds (by simp [one]))
    intro x y hx hy
    have t := haar.dense_of_ae ((x.property n).and (y.property n))
    have nonempty : ({z : Spinor | z*x.val⁻¹ ∈ U n} ∩ {z | z*y.val⁻¹ ∈ U n}).Nonempty :=
      ⟨a,hx,hy⟩
    obtain ⟨z,⟨zx,zy⟩,u,w⟩ := t.exists_mem_open
      (((op n).preimage (continuous_id.mul continuous_const)).inter
        ((op n).preimage (continuous_id.mul continuous_const))) nonempty
    refine (dist_triangle_left (v x) (v y) (f z)).trans_lt ?_
    exact (add_lt_add (zx u) (zy w)).trans (by linarith)
  have lim (a : Spinor) : ∃ b, Tendsto v (comap Subtype.val (𝓝 a)) (𝓝 b) := by
    have : (comap (Subtype.val : S → Spinor) (𝓝 a)).NeBot :=
      mem_closure_iff_comap_neBot.mp (dense a)
    apply CompleteSpace.complete
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance,fun ε he => ?_⟩
    obtain ⟨V,hV,small⟩ := osc a ε he
    refine ⟨v '' (Subtype.val ⁻¹' V),image_mem_map (preimage_mem_comap hV),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact small x y hx hy
  have cv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨V,hV,small⟩ := osc a ε he
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hV] with x hx
    exact small x a hx (mem_of_mem_nhds hV)
  refine ⟨dense.extend v,dense.continuous_extend lim,?_⟩
  filter_upwards [aeS] with a ha
  exact dense.extend_eq cv ⟨a,ha⟩

end
end FromAxioms.OrbitContinuity
