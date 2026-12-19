import math.OneLevel
import physics.OrderedLaboratories

namespace Theory.OneLevel
noncomputable section
open Set StateFromTests WeightedTables ModelOperations

variable {S B T U : Type*} (E : Experiment S B B T U) {n : ℕ} (tests : Fin n → U)

/-- A1 on the original recorded tests implies A1 on this projection
when the marginal is read on the same bit. -/
theorem projected (a1 : Axioms.A1 (BitGeometry.tables E))
    (marginal : ∀ i, ∃ u, ∀ b, E.bit b u = E.bit (E.right b) (tests i)) :
    Axioms.A1 (chart E tests) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b ha hb hab
  obtain ⟨z,hz⟩ := a1 (mem_range_self x) (mem_range_self y) ha hb hab
  have h (u : U) : E.bit z u = a * E.bit x u + b * E.bit y u := congrFun hz u
  refine ⟨z,Prod.ext (Prod.ext ?_ (funext fun i => h (tests i)))
    (Prod.ext ?_ (funext ?_))⟩
  · simpa [readings] using hab.symm
  · simpa [readings] using hab.symm
  · intro i
    obtain ⟨u,hu⟩ := marginal i
    have eq := h u
    rw [hu,hu,hu] at eq
    exact eq

variable [Nonempty B]

private def weighted (mix : Axioms.A1 (chart E tests)) : StateCount.System where
  V := Readings n × Readings n
  states := cone (range (readings E tests))
  zero := WeightedTables.zero (range_nonempty _)
  plus := WeightedTables.plus mix
  scale := fun hx _ ht => WeightedTables.scale hx ht

/-- The second projection spans at least as many directions as the
first. BitCoordinates bounds both by the dimension of the first projection. -/
theorem marginal_injective (mix : Axioms.A1 (chart E tests))
    (a7 : Axioms.A9 E) (a4 : Axioms.BitCoordinates E tests) (s : S) :
    Function.Injective E.right := by
  let M := weighted E tests mix
  let fst := LinearMap.fst ℝ (Readings n) (Readings n)
  let snd := LinearMap.snd ℝ (Readings n) (Readings n)
  let P := Submodule.span ℝ (cone (range (readings E tests)))
  let f := fst.domRestrict P
  let g := snd.domRestrict P
  have inj : Function.Injective f := by
    apply StateCount.System.injective (S := M)
    intro x hx y hy eq
    obtain ⟨a,_,_,⟨b,rfl⟩,ex⟩ := hx
    obtain ⟨c,_,_,⟨d,rfl⟩,ey⟩ := hy
    change x.val.1 = y.val.1 at eq
    rw [ex,ey] at eq
    have same : a = c := by simpa [readings] using congrArg Prod.fst eq
    subst c
    apply Subtype.ext
    rw [ex,ey]
    by_cases az : a = 0
    · rw [az,zero_smul,zero_smul]
    have h : a • coords E tests b = a • coords E tests d := congrArg Prod.snd eq
    rw [a4.1 (smul_right_injective _ az h)]
  have incl : LinearMap.range f ≤ LinearMap.range g := by
    unfold f g P
    rw [LinearMap.range_domRestrict,LinearMap.range_domRestrict,
      Submodule.map_span,Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨a,ha,_,⟨b,rfl⟩,rfl⟩,rfl⟩
    obtain ⟨z,_,hz⟩ := a7 s b
    refine ⟨a • readings E tests z,⟨a,ha,_,mem_range_self _,rfl⟩,?_⟩
    change a • ((1:ℝ),coords E tests (E.right z)) = a • ((1:ℝ),coords E tests b)
    rw [hz]
  have full := Submodule.finrank_mono incl
  rw [LinearMap.finrank_range_of_inj inj] at full
  have rank := g.finrank_range_add_finrank_ker
  have gi : Function.Injective g := LinearMap.ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (by omega))
  have mem (x : B) : readings E tests x ∈ P := Submodule.subset_span
    (show readings E tests x ∈ M.states from
      ⟨1,zero_le_one,_,mem_range_self x,(one_smul _ _).symm⟩)
  intro x y h
  have e : g ⟨_,mem x⟩ = g ⟨_,mem y⟩ := by
    change ((1:ℝ),coords E tests (E.right x)) = ((1:ℝ),coords E tests (E.right y))
    rw [h]
  exact a4.1 (congrArg (fun z : P => z.val.1.2) (gi e))

theorem one_state (a1 : Axioms.A1 (chart E tests)) (a7 : Axioms.A9 E)
    (a4 : Axioms.BitCoordinates E tests) : Subsingleton S := by
  constructor
  intro s t
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨x,hx,ex⟩ := a7 s b
  obtain ⟨y,hy,ey⟩ := a7 t b
  have eq := marginal_injective E tests a1 a7 a4 s (ex.trans ey.symm)
  exact hx.symm.trans ((congrArg E.left eq).trans hy)

section Face
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : Operations V) (R : Operations W)
  (P : Experiment L.states R.states R.states T U)

/-- Use OmissionFace for the no outcome of the test in question. The sharp
readout supplies a preparation of the bit, so no inhabitance or
one-level dimension assumption is needed. -/
theorem unique_yes (a1 : Axioms.A1 (chart P tests)) (a7 : Axioms.A9 P)
    (a4 : Axioms.BitCoordinates P tests) (no : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)
    (faceEmbedding : Axioms.OmissionFace L R no j) :
    {x ∈ R.states | 1 - no x = 1}.Subsingleton := by
  intro x hx y hy
  let _ : Nonempty R.states := ⟨x,hx.1⟩
  have small := (subsingleton_coe L.states).mp (one_state P tests a1 a7 a4)
  have face := small.image j
  rw [faceEmbedding.2] at face
  exact face ⟨hx.1,sub_eq_self.mp hx.2⟩ ⟨hy.1,sub_eq_self.mp hy.2⟩

/-- The usual form for a specified binary yes effect in weight-one
coordinates. The family subspace rule supplies the omitted complement
for each complete binary readout. -/
theorem single_level_face (a1 : Axioms.A1 (chart P tests)) (a7 : Axioms.A9 P)
    (a4 : Axioms.BitCoordinates P tests) (w e : Module.Dual ℝ W)
    (unit : ∀ x ∈ R.states, w x = 1) (j : V →ₗ[ℝ] W)
    (faceEmbedding : Axioms.OmissionFace L R (w - e) j) :
    {x ∈ R.states | e x = 1}.Subsingleton := by
  have agree : {x ∈ R.states | e x = 1} = {x ∈ R.states | 1 - (w - e) x = 1} := by
    ext x
    refine and_congr_right fun hx => ?_
    rw [LinearMap.sub_apply,unit x hx,sub_sub_cancel]
  rw [agree]
  exact unique_yes tests L R P a1 a7 a4 _ _ faceEmbedding
end Face
end
end Theory.OneLevel
