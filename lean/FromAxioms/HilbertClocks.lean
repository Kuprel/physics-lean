import FromAxioms.PhysicalSources
import FromAxioms.PartOnePremises
import FromAxioms.Stone

/-!
# Stationary evolution from Hilbert clock comparisons

The readings are reversible labels from one reference, with complex
overlaps measured against a phase reference. Distance comparisons suffice
to recognize a change. Countable resolution is required only on each
individual orbit, even when the ambient Hilbert space is nonseparable.
-/
namespace FromAxioms
noncomputable section
open Set Filter Topology MeasureTheory PartOnePremises
open scoped InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace HilbertClocks

def move (D : ℝ → Equiv.Perm E) (a b : ℝ) (x : E) := D b ((D a).symm x)

end HilbertClocks

open HilbertClocks

/-- A19 for isolated Hilbert systems. Distance to a reference vector
is a phase-sensitive comparison. The sample times can depend on the input. -/
structure SourceNode.A19.hilbertClock (D : ℝ → Equiv.Perm E) : Prop where
  overlap : ∀ t x y, ⟪D t x, D t y⟫_ℂ = ⟪x, y⟫_ℂ
  compare : ∀ a b s x y, dist (move D (a+s) (b+s) x) y = dist (move D a b x) y
  measurable : ∀ x y, Measurable fun t => dist (move D 0 t x) y
  samples : ∀ x, ∃ r : ℕ → ℝ, ∀ t ε, 0 < ε →
    ∃ n, dist (move D 0 t x) (move D 0 (r n) x) < ε

namespace HilbertClocks
open SourceNode

/-- Preservation of overlaps forces complex linearity, including the phase. -/
def unitary (f : Equiv.Perm E) (h : ∀ x y, ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ) :
    E ≃ₗᵢ[ℂ] E :=
  let L : E ≃ₗ[ℂ] E := {
    toEquiv := f
    map_add' := by
      intro x y
      apply ext_inner_left ℂ
      intro z
      obtain ⟨w,rfl⟩ := f.surjective z
      change ⟪f w, f (x+y)⟫_ℂ = ⟪f w, f x + f y⟫_ℂ
      simp only [h,inner_add_right]
    map_smul' := by
      intro c x
      apply ext_inner_left ℂ
      intro z
      obtain ⟨w,rfl⟩ := f.surjective z
      change ⟪f w, f (c • x)⟫_ℂ = ⟪f w, c • f x⟫_ℂ
      simp only [h,inner_smul_right] }
  L.isometryOfInner h

variable {D : ℝ → Equiv.Perm E}

/-- Use one reference at both ends. No interval maps are supplied. -/
def propagator (h : A19.hilbertClock D) (a b : ℝ) : E ≃ₗᵢ[ℂ] E :=
  (unitary (D a) (h.overlap a)).symm.trans (unitary (D b) (h.overlap b))

theorem evaluates (h : A19.hilbertClock D) (a b : ℝ) (x : E) :
    propagator h a b x = move D a b x := rfl

theorem compose (h : A19.hilbertClock D) (a b c : ℝ) :
    propagator h b c * propagator h a b = propagator h a c := by
  ext x
  change move D b c (move D a b x) = move D a c x
  simp [move]

theorem shift (h : A19.hilbertClock D) : TimeShift (propagator h) := by
  intro a b s
  ext x
  apply dist_eq_zero.mp
  exact (h.compare a b s x (move D a b x)).trans (dist_self _)

/-- A countable cover by preimages of small balls has a member of
positive measure. Its difference set contains a neighborhood of zero. -/
theorem close_times (h : A19.hilbertClock D) (x : E) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ u v, u - v = t ∧ dist (move D 0 u x) (move D 0 v x) < ε := by
  obtain ⟨r,hr⟩ := h.samples x
  let S := fun n => {t | dist (move D 0 t x) (move D 0 (r n) x) < ε / 2}
  have cover : ⋃ n, S n = univ :=
    eq_univ_of_forall fun t => mem_iUnion.mpr (hr t _ (half_pos he))
  obtain ⟨n,hn⟩ : ∃ n, 0 < volume (S n) := by
    by_contra! f
    have z : volume (⋃ n, S n) = 0 := measure_iUnion_null_iff.mpr
      (fun n => nonpos_iff_eq_zero.mp (f n))
    rw [cover] at z
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' z
  have hm : MeasurableSet (S n) := measurableSet_lt (h.measurable x _) measurable_const
  filter_upwards [Measure.sub_mem_nhds_zero_of_addHaar_pos volume (S n) hm hn] with t ht
  obtain ⟨u,hu,v,hv,e⟩ := Set.mem_sub.mp ht
  refine ⟨u,v,e,lt_of_le_of_lt (dist_triangle_right _ _ (move D 0 (r n) x)) ?_⟩
  exact (add_lt_add hu hv).trans_eq (add_halves ε)

theorem strong (h : A19.hilbertClock D) (x : E) :
    Continuous fun t => propagator h 0 t x := by
  let U := propagator h
  have add (a b : ℝ) : U 0 (a+b) x = U 0 a (U 0 b x) := by
    rw [show U 0 (a+b) = U 0 a * U 0 b from group_law_of_TimeShift U (compose h) (shift h) a b]
    rfl
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε he
  have lim : Tendsto (fun t => t - a) (𝓝 a) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (tendsto_id : Tendsto (fun x => x) (𝓝 a) (𝓝 a)).sub_const a
  filter_upwards [lim.eventually (close_times h x he)] with t ht
  obtain ⟨u,v,eq,small⟩ := ht
  change dist (U 0 t x) (U 0 a x) < ε
  have tam : t = (a-v)+u := by linarith
  have dist_eq (b c : ℝ) : dist (U 0 (b+u) x) (U 0 (b+c) x) =
      dist (U 0 u x) (U 0 c x) := by
    rw [add,add,(U 0 b).dist_map]
  have near := dist_eq (a-v) v
  rw [← tam, sub_add_cancel] at near
  exact near.trans_lt small

/-- The propagators agree pointwise with the original clock labels. -/
theorem stationary_time_law (h : A19.hilbertClock D) :
    ∃ U : ℝ → ℝ → E ≃ₗᵢ[ℂ] E, (∀ a b x, U a b x = move D a b x) ∧
      (∀ x, U 0 0 x = x) ∧ (∀ a b c, U b c * U a b = U a c) ∧
      TimeShift U ∧ (∀ x, Continuous fun t => U 0 t x) := by
  refine ⟨propagator h,evaluates h,?_,compose h,shift h,strong h⟩
  intro x
  simp [evaluates, move]

/-- Stone's generator for the measured motion, on its full derivative domain. -/
theorem generator [CompleteSpace E] (h : A19.hilbertClock D) :
    ∃! H : E →ₗ.[ℂ] E, IsSelfAdjoint H ∧
      (∀ x : H.domain, ∀ t, HasDerivAt (fun s => move D 0 s x.val)
        (-Complex.I • move D 0 t (H x)) t) ∧
      ∀ x t, x ∈ H.domain ↔ DifferentiableAt ℝ (fun s => move D 0 s x) t := by
  obtain ⟨U,eq,zero,comp,s1,cont⟩ := stationary_time_law h
  have act (s t : ℝ) (x : E) : U 0 (s+t) x = U 0 s (U 0 t x) := by
    rw [group_law_of_TimeShift U comp s1]
    rfl
  simpa only [eq] using Stone.stone (E := E) ⟨U 0, zero, act, cont⟩

/-- Conversely, any strongly continuous unitary group realizes the
comparisons, even on a Hilbert space without a countable basis. -/
theorem of_flow (F : Stone.Flow E) :
    A19.hilbertClock (fun t => (F.U t).toEquiv) := by
  have eval (a b : ℝ) (x : E) :
      move (fun t => (F.U t).toEquiv) a b x = F.U (b-a) x := by
    change F.U b ((F.U a).symm x) = _
    have eq := F.add (b-a) a ((F.U a).symm x)
    rwa [sub_add_cancel,LinearIsometryEquiv.apply_symm_apply] at eq
  refine ⟨fun t x y => (F.U t).inner_map_map x y,?_,?_,?_⟩
  · intro a b s x y
    rw [eval,eval,add_sub_add_right_eq_sub]
  · intro x y
    simp only [eval,sub_zero]
    exact ((F.strong x).dist continuous_const).measurable
  · intro x
    refine ⟨TopologicalSpace.denseSeq ℝ,fun t ε he => ?_⟩
    simp only [eval,sub_zero]
    obtain ⟨δ,hd,close⟩ := Metric.continuousAt_iff.mp ((F.strong x).continuousAt (x := t)) ε he
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq ℝ) t δ hd
    exact ⟨n,by rw [dist_comm]; exact close ((dist_comm _ _).trans_lt hn)⟩

end HilbertClocks
end
end FromAxioms
