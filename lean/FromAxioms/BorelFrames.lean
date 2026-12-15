import FromAxioms.SpinPoincare

/-!
# Measurable spinor frames

Use the subspace topologies on the momentum shells and the Borel sets.
The two explicit formulas of SpinOrbit give Borel frames. The construction
allows a discontinuity between charts on the light cone.
-/

namespace FromAxioms.BorelFrames
open SpinOrbit SpinFrame Wigner SpinPoincare Matrix Topology
noncomputable section
variable {m : ℝ}

instance shellTopology (m : ℝ) : TopologicalSpace (Shell m) :=
  TopologicalSpace.induced Shell.momentum inferInstance

instance shellMeasurable (m : ℝ) : MeasurableSpace (Shell m) :=
  MeasurableSpace.comap Shell.momentum inferInstance

instance shellBorel (m : ℝ) : BorelSpace (Shell m) :=
  ⟨by rw [shellMeasurable, show (inferInstance : MeasurableSpace Four) = borel Four from BorelSpace.measurable_eq]; exact borel_comap.symm⟩

theorem embedding (m : ℝ) : IsEmbedding (@Shell.momentum m) :=
  ⟨⟨rfl⟩,fun _ _ h => Shell.ext h⟩

instance (m : ℝ) : SecondCountableTopology (Shell m) := (embedding m).secondCountableTopology
instance (m : ℝ) : T2Space (Shell m) := (embedding m).t2Space

theorem continuous_momentum : Continuous (@Shell.momentum m) := (embedding m).continuous

theorem shell_continuous {X : Type*} [TopologicalSpace X] {f : X → Shell m} :
    Continuous f ↔ Continuous (fun x => (f x).momentum) :=
  (embedding m).toIsInducing.continuous_iff

theorem continuous_action : Continuous (fun e : Spinor × Shell m => e.1 • e.2) := by
  apply shell_continuous.mpr
  exact (SpinTopology.continuous_matrix.comp continuous_fst).matrix_mulVec
    (continuous_momentum.comp continuous_snd)

instance (m : ℝ) : ContinuousSMul Spinor (Shell m) := ⟨continuous_action⟩

abbrev Entries := Fin 2 → Fin 2 → ℂ
def entries (A : Spinor) : Entries := mat A

instance spinCountable : SecondCountableTopology Spinor := by
  let h : IsEmbedding entries := ⟨⟨rfl⟩,mat_injective⟩
  exact h.secondCountableTopology

instance spinMeasurable : MeasurableSpace Spinor := MeasurableSpace.comap entries inferInstance

instance spinBorel : BorelSpace Spinor :=
  ⟨by rw [spinMeasurable,show (inferInstance : MeasurableSpace Entries) = borel Entries from BorelSpace.measurable_eq]; exact borel_comap.symm⟩

instance spinCompact : LocallyCompactSpace Spinor := by
  let : LocallyCompactSpace Mat := (inferInstance : LocallyCompactSpace Entries)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

instance motionCountable : SecondCountableTopology Lifted :=
  (coordinates spinFrames).isEmbedding.secondCountableTopology

instance motionCompact : LocallyCompactSpace Lifted :=
  (coordinates spinFrames).isClosedEmbedding.locallyCompactSpace

instance motionMeasurable : MeasurableSpace Lifted := borel Lifted
instance motionBorel : BorelSpace Lifted := ⟨rfl⟩

theorem shift : Continuous (fun g : Lifted => g.shift) :=
  continuous_fst.comp (coordinates spinFrames).continuous

theorem linear : Continuous (fun g : Lifted => g.linear) :=
  continuous_snd.comp (coordinates spinFrames).continuous

theorem measurable_triangle (k : Shell m) (i j : Fin 2) :
    Measurable (fun p => triangle k p i j) := by
  have a (i : Fin 4) : Measurable (fun p : Shell m => p.momentum i) :=
    ((continuous_apply i).comp continuous_momentum).measurable
  fin_cases i <;> fin_cases j <;> simp only [triangle] <;> simp <;> fun_prop

theorem measurable_chart (k : Shell m) (i j : Fin 2) :
    Measurable (fun p => chart k p i j) := by
  have a (i : Fin 4) : Measurable (fun p : Shell m => p.momentum i) :=
    ((continuous_apply i).comp continuous_momentum).measurable
  have f : Measurable (fun p : Shell m => SpinOrbit.flip • p) := (continuous_action.comp (continuous_const.prodMk continuous_id)).measurable
  have eq (p : Shell m) : chart k p i j = if 0 < p.momentum 0 + p.momentum 3 then
      triangle k p i j else (mat SpinOrbit.flip⁻¹ * triangle k (SpinOrbit.flip • p)) i j := by
    unfold chart
    split <;> rfl
  simp only [eq,Matrix.mul_apply,Fin.sum_univ_two]
  refine Measurable.ite (measurableSet_lt (measurable_const (a := (0:ℝ))) ((a 0).add (a 3)))
    (measurable_triangle k i j) ?_
  exact (measurable_const.mul ((measurable_triangle k 0 j).comp f)).add
    (measurable_const.mul ((measurable_triangle k 1 j).comp f))

theorem frames (k : Shell m) (h : ∀ p, ∃ A : Spinor, A • k = p) (hk : Axial k) :
    Measurable (representatives k h) := by
  have e : Measurable (lift k h) := by
    apply (measurable_comap_iff (g := entries)).mpr
    refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ fun j => ?_)
    simp only [Function.comp_apply,entries,lift_mat k h hk]
    exact measurable_chart k i j
  exact e.mul measurable_const

theorem massive_frames (hm : 0 < m) :
    Measurable (representatives (rest hm) (massive hm)) :=
  frames _ _ ⟨rfl,rfl,by simpa [rest] using hm⟩

theorem light_frames : Measurable (representatives lightRay massless) :=
  frames _ _ ⟨rfl,rfl,by change (0:ℝ) < 1 + 1; norm_num⟩

end
end FromAxioms.BorelFrames
