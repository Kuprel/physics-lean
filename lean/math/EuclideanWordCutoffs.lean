import math.EuclideanWordFinite
import math.EuclideanWordDuality

/-!
# Removing distinct regulators using only scalar tests at separated times
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory CyclicDictionary SpatialSource HamiltonianDictionary
open scoped InnerProductSpace

variable {I : Type*} {X : Type} {l : Filter I} [l.NeBot]
    {f g : I → Table X} {s t : Table X}

def Agree (l : Filter I) (f g : I → Table X) :=
  ∀ w, Tendsto (fun i => f i w - g i w) l (𝓝 0)

omit [l.NeBot] in
theorem transfer_limit (hf : Tendsto f l (𝓝 s)) (e : Agree l f g) :
    Tendsto g l (𝓝 s) := by
  apply tendsto_pi_nhds.mpr
  intro w
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_pi_nhds.mp hf w).sub (e w)

theorem agree_iff (hf : Tendsto f l (𝓝 s)) (hg : Tendsto g l (𝓝 t)) :
    Agree l f g ↔ s = t := by
  refine ⟨fun e => tendsto_nhds_unique (transfer_limit hf e) hg,?_⟩
  rintro rfl w
  simpa only [sub_self] using (tendsto_pi_nhds.mp hf w).sub (tendsto_pi_nhds.mp hg w)

/-- A common cluster limit along one refinement need not be a continuum
prediction independent of the choice of refinement. -/
theorem common_cluster (h : ∀ᶠ i in l, Admissible (f i)) (e : Agree l f g) :
    ∃ s : Table X, Admissible s ∧ Tendsto f (Ultrafilter.of l) (𝓝 s) ∧
      Tendsto g (Ultrafilter.of l) (𝓝 s) := by
  obtain ⟨s,a,b⟩ := cluster h
  exact ⟨s,a,b,transfer_limit b fun w => (e w).mono_left (Ultrafilter.of_le _)⟩

section
variable [TopologicalSpace X]

/-- A bound independent of the cutoff may start at a different index
for each nearby pair of probes. -/
def EquicontinuousAtLimit (l : Filter I) (f : I → Table X) :=
  ∀ a, ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝 a, ∀ᶠ i in l, Variation (f i) b a ε

theorem regular_limit (h : EquicontinuousAtLimit l f) (e : Tendsto f l (𝓝 s)) : Regular s := by
  intro a ε hε
  filter_upwards [h a ε hε] with b hb
  exact (closed_variation b a ε).mem_of_tendsto e hb

theorem admissible_and_regular (h : ∀ᶠ i in l, Admissible (f i))
    (r : EquicontinuousAtLimit l f) (a : Tendsto f l (𝓝 s)) :
    Admissible s ∧ Regular s := ⟨limit h a,regular_limit r a⟩

end

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]

theorem cutoff_iff (hf : ∀ᶠ i in l, Admissible (f i)) (hg : ∀ᶠ i in l, Admissible (g i))
    (rf : EquicontinuousAtLimit l f) (rg : EquicontinuousAtLimit l g)
    (a : Tendsto f l (𝓝 s)) (b : Tendsto g l (𝓝 t)) :
    Agree l f g ↔ Sample.Equivalent (limit hf a).cyclic (limit hg b).cyclic :=
  (agree_iff a b).trans ((limit hf a).reconstruct (limit hg b)
    (regular_limit rf a) (regular_limit rg b))

/-- Even for separately specified continuum theories, no cross-model
identification of states at finite cutoff is needed. -/
theorem independent {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : Sample X E} {N : Sample X K} (m : M.Cyclic) (n : N.Cyclic)
    (ca : Continuous M.A) (cb : Continuous N.A)
    (a : Tendsto f l (𝓝 M.table)) (b : Tendsto g l (𝓝 N.table)) :
    Agree l f g ↔ Sample.Equivalent m n :=
  (agree_iff a b).trans (Sample.duality_iff m n ca cb)

omit [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem one_cauchy {f g : ℕ → Table X}
    (hf : ∀ᶠ i in atTop, Admissible (f i))
    (rf : EquicontinuousAtLimit atTop f)
    (a : ∀ w, CauchySeq (fun i => f i w)) (e : Agree atTop f g) :
    ∃! s, Admissible s ∧ Regular s ∧ Tendsto f atTop (𝓝 s) ∧ Tendsto g atTop (𝓝 s) := by
  choose s h using fun w => cauchySeq_tendsto_of_complete (a w)
  have c : Tendsto f atTop (𝓝 s) := tendsto_pi_nhds.mpr h
  exact ⟨s,⟨limit hf c,regular_limit rf c,c,transfer_limit c e⟩,
    fun _ q => tendsto_nhds_unique q.2.2.1 c⟩

end
end Theory.EuclideanWord
