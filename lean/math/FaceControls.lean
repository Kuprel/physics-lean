import math.MatrixBasis
import math.RegisterExtension
import math.RegisterLocality
import math.PerfectReadout
import math.CompleteReadouts

/-!
# Controls on a face in arbitrary coordinates

Two linear charts with the same image of a spanning set differ by a
linear automorphism if one chart is faithful. For density matrices that
automorphism normalizes the unitary conjugations, even if it reverses
orientation. Thus the available extensions and restrictions of the full
unitary family do not depend on the choice of face coordinates.
-/
namespace Theory.FaceControls
noncomputable section
open Set Matrix QuantumOperations QuantumCone ModelOperations OmitOutcome
open MatrixBasis RegisterExtension RegisterLocality CompleteReadouts
open StateAutomorphisms KadisonWigner UnitaryActions
open scoped ComplexOrder

section Factorization
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Surjectivity on the image suffices. Injectivity of the second
chart is a conclusion. -/
theorem factor {S : Set V} (span : Submodule.span ℝ S = ⊤) {i j : V →ₗ[ℝ] W}
    (hi : Function.Injective i) (image : ⇑j '' S = ⇑i '' S) :
    ∃ b : V ≃ₗ[ℝ] V, ⇑b '' S = S ∧ ∀ x, j x = i (b x) := by
  let a := i.leftInverse ∘ₗ j
  have left (x) : i.leftInverse (i x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) x
  have onto : ⇑a '' S = S := by
    rw [show ⇑a = ⇑i.leftInverse ∘ ⇑j from rfl,image_comp,image,← image_comp,
      show ⇑i.leftInverse ∘ ⇑i = id from funext left,image_id]
  have surj : Function.Surjective a := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← span]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y,_,hy⟩ := onto.symm.subset hx
    exact ⟨y,hy⟩
  refine ⟨LinearEquiv.ofBijective a ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩,onto,?_⟩
  have eq : j = i.comp a := by
    apply LinearMap.ext_on span
    intro x hx
    obtain ⟨y,_,hy⟩ := image.subset (mem_image_of_mem _ hx)
    change j x = i (i.leftInverse (j x))
    rw [← hy,left]
  exact fun x => LinearMap.congr_fun eq x

end Factorization

variable {k n : ℕ} {i j : Space k →ₗ[ℝ] Space n}
  {p : Module.Dual ℝ (Space n)}

theorem injective (h : Subsystem (family k) (family n) p i) : Function.Injective i :=
  StateCount.System.injective i (WeightedOmission.faithful
    (MatrixLabs.normalized k).symm (MatrixLabs.normalized n).symm ⟨h.faithful,h.face⟩)

/-- An exact image is enough to recover faithfulness, both directions
for tests, and both directions for unitary transformations. -/
theorem of_image (model : Subsystem (family k) (family n) p i)
    (face : ⇑j '' (family k).states = {y ∈ (family n).states | p y = 0}) :
    Subsystem (family k) (family n) p j := by
  have image := face.trans model.face.symm
  have inj := injective model
  obtain ⟨b,hb,e⟩ := factor (states_span k) inj image
  obtain ⟨s,h⟩ := classify b hb
  have into : MapsTo b (family k).states (family k).states :=
    fun _ hx => hb.subset (mem_image_of_mem _ hx)
  have back : MapsTo b.symm (family k).states (family k).states := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hb.symm.subset hx
    rwa [b.symm_apply_apply]
  refine ⟨fun x _ y _ he => b.injective (inj ((e x).symm.trans (he.trans (e y)))),
    face,?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨g',hg',push⟩ := h.push hg
    obtain ⟨f,hf,ext⟩ := model.extend g' hg'
    exact ⟨f,hf,fun x hx => by rw [e,ext _ (into hx),e,push]⟩
  · intro f hf hface
    rw [image] at hface
    obtain ⟨g,hg,res⟩ := model.restrict f hf hface
    obtain ⟨g',hg',pull⟩ := h.pull hg
    exact ⟨g',hg',fun x hx => by rw [e,res _ (into hx),e,pull]⟩
  · intro g hg
    obtain ⟨f,hf,ext⟩ := model.extendTest (g.comp b.symm.toLinearMap)
      (fun _ hx => (family k).valid _ hg (back hx))
    refine ⟨f,hf,fun x hx => ?_⟩
    rw [e,ext _ (into hx),LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,b.symm_apply_apply]
  · intro f hf
    obtain ⟨g,hg,res⟩ := model.restrictTest f hf
    exact ⟨g.comp b.toLinearMap,fun _ hx => (family k).valid _ hg (into hx),
      fun x hx => by rw [e]; exact res _ (into hx)⟩

/-- A complete readout determines the whole face structure of the
standard unitary family, including for a different proposed embedding. -/
theorem of_readout (hk : 1 ≤ k) (Q : Complete (family (k+1)) (k+1))
    {j : Space k →ₗ[ℝ] Space (k+1)}
    (face : ⇑j '' (family k).states = {y ∈ (family (k+1)).states | Q.p 0 y = 0}) :
    Subsystem (family k) (family (k+1)) (Q.p 0) j := by
  obtain ⟨_,model⟩ := PerfectReadout.all_measurements k hk Q.x Q.p
    Q.state Q.test Q.exact_on Q.total
  exact of_image model face

section Comparison

variable {L : Operations (Space k)} {R : Operations (Space n)}
  (model : Subsystem (family k) (family n) p j)
  (states : L.states = (family k).states)

include model states

/-- Extension from the actual smaller laboratory and restriction to
the standard one give an upper bound on its controls. -/
theorem upper (large : R.changes ≤ (family n).changes) (ext : Extends L R j) :
    L.changes ≤ (family k).changes := by
  intro g hg
  obtain ⟨f,hf,act⟩ := ext g hg
  have onto := L.onto g hg
  rw [states] at act onto
  obtain ⟨u,hu,e⟩ := model.restrict _ (large hf) (face_onto (O := family k) onto act)
  have eq : g = u := LinearMap.ext_on (states_span k) fun x hx =>
    injective model ((act x hx).symm.trans (e x hx))
  exact eq.symm ▸ hu

/-- Restriction to the actual smaller laboratory and extension from
the standard one give the opposite bound. -/
theorem lower (large : (family n).changes ≤ R.changes) (res : Restricts L R j) :
    (family k).changes ≤ L.changes := by
  intro g hg
  obtain ⟨f,hf,act⟩ := model.extend g hg
  have face := face_onto (O := family k) ((family k).onto _ hg) act
  rw [← states] at face
  obtain ⟨u,hu,e⟩ := res _ (large hf) face
  rw [states] at e
  have eq : g = u := LinearMap.ext_on (states_span k) fun x hx =>
    injective model ((act x hx).symm.trans (e x hx))
  exact eq.symm ▸ hu

theorem extends_of_le (small : L.changes ≤ (family k).changes)
    (large : (family n).changes ≤ R.changes) : Extends L R j := by
  intro g hg
  obtain ⟨f,hf,act⟩ := model.extend _ (small hg)
  rw [← states] at act
  exact ⟨f,large hf,act⟩

theorem restricts_of_le (small : (family k).changes ≤ L.changes)
    (large : R.changes ≤ (family n).changes) : Restricts L R j := by
  intro f hf face
  rw [states] at face
  obtain ⟨g,hg,act⟩ := model.restrict _ (large hf) face
  rw [← states] at act
  exact ⟨g,small hg,act⟩

theorem extend_iff (eq : R.changes = (family n).changes) :
    Extends L R j ↔ L.changes ≤ (family k).changes :=
  ⟨upper model states eq.le,fun h => extends_of_le model states h eq.ge⟩

theorem restrict_iff (eq : R.changes = (family n).changes) :
    Restricts L R j ↔ (family k).changes ≤ L.changes :=
  ⟨lower model states eq.ge,fun h => restricts_of_le model states h eq.le⟩

end Comparison

/-- A fixed complete readout, without imposing any assumptions on
the change monoid. -/
def basisReadout (n : ℕ) : Complete (family n) n where
  x i := ⟨basisP i,hermitian_mem_span (Universal.ketbra_posSemidef _).isHermitian⟩
  p i := MatrixLabs.read (basisP i)
  state i := ketbra_mem (by simp)
  test i := MatrixLabs.read_effect ⟨Universal.ketbra_posSemidef _,complement_density (ketbra_mem (by simp))⟩
  exact_on i j := by
    change (basisP i * basisP j).trace.re = _
    rw [basisP_eq,trace_single_mul,one_smul,basisP_eq]
    simp [Matrix.single_apply,eq_comm]
    split <;> simp
  total y hy := by
    change ∑ i, (basisP i * y.val).trace.re = 1
    simp only [basisP_eq,trace_single_mul,one_smul,← Complex.re_sum]
    exact congrArg Complex.re hy.2

theorem read_basis (i : Fin n) (y : Space n) :
    (basisReadout n).p i y = (y.val i i).re := by
  change (basisP i * y.val).trace.re = _
  rw [basisP_eq,trace_single_mul,one_smul]

end
end Theory.FaceControls
