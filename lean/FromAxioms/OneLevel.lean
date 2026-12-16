import FromAxioms.OrderedLaboratories

/-!
# A one-level system beside a bit

A one-level system and a bit together have two levels. Test that same
bit both directly and by reading its bit marginal. Both lists of readings
have the same range by A4. A7 makes the first list injective. By A1 the
joint list has a convex range, so finite-dimensional rank makes the other
list injective too. This leaves no freedom in the one-level preparation.

Only these two lists of bit probabilities are used. There is no test
separation hypothesis on the one-level system.
-/
namespace FromAxioms.OneLevel
noncomputable section
open Set StateFromTests WeightedTables ModelOperations

abbrev Readings (n : ℕ) := ℝ × (Fin n → ℝ)

variable {S B T U : Type*} (E : Experiment S B B T U) {n : ℕ} (tests : Fin n → U)

def readings (b : B) : Readings n × Readings n :=
  ((1,coords E tests b),(1,coords E tests (E.right b)))

/-- The projection to the two recorded lists. A1 inspects just the
state set. Adding the two constant coordinates preserves mixtures. -/
def chart : Operations (Readings n × Readings n) where
  states := range (readings E tests)
  effects := {e | ∀ b, e (readings E tests b) ∈ Icc (0:ℝ) 1}
  changes := ⊥
  onto := by
    intro g hg
    rw [Submonoid.mem_bot] at hg
    subst g
    exact image_id _
  valid := by
    rintro e he _ ⟨b,rfl⟩
    exact he b

/-- A1 on the original recorded tests implies A1 on this projection
when the marginal is read on the same bit. -/
theorem projected (a1 : SourceNode.A1 (BitGeometry.tables E))
    (marginal : ∀ i, ∃ u, ∀ b, E.bit b u = E.bit (E.right b) (tests i)) :
    SourceNode.A1 (chart E tests) := by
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

private def weighted (mix : SourceNode.A1 (chart E tests)) : StateCount.System where
  V := Readings n × Readings n
  states := cone (range (readings E tests))
  zero := WeightedTables.zero (range_nonempty _)
  plus := WeightedTables.plus mix
  scale := fun hx _ ht => WeightedTables.scale hx ht

/-- The second projection spans at least as many directions as the
first. A7 bounds both by the dimension of the first projection. -/
theorem marginal_injective (mix : SourceNode.A1 (chart E tests))
    (a4 : SourceNode.A4 E) (a7 : SourceNode.A7 E tests) (s : S) :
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
    rw [a7 (smul_right_injective _ az h)]
  have incl : LinearMap.range f ≤ LinearMap.range g := by
    unfold f g P
    rw [LinearMap.range_domRestrict,LinearMap.range_domRestrict,
      Submodule.map_span,Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨a,ha,_,⟨b,rfl⟩,rfl⟩,rfl⟩
    obtain ⟨z,_,hz⟩ := a4 s b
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
  exact a7 (congrArg (fun z : P => z.val.1.2) (gi e))

theorem one_state (a1 : SourceNode.A1 (chart E tests)) (a4 : SourceNode.A4 E)
    (a7 : SourceNode.A7 E tests) : Subsingleton S := by
  constructor
  intro s t
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨x,hx,ex⟩ := a4 s b
  obtain ⟨y,hy,ey⟩ := a4 t b
  have eq := marginal_injective E tests a1 a4 a7 s (ex.trans ey.symm)
  exact hx.symm.trans ((congrArg E.left eq).trans hy)

section Face
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : Operations V) (R : Operations W)
  (P : Experiment L.states R.states R.states T U)

/-- Use A15 for the no outcome of the test in question. The sharp
readout supplies a preparation of the bit, so no inhabitance or
one-level dimension assumption is needed. -/
theorem unique_yes (a1 : SourceNode.A1 (chart P tests)) (a4 : SourceNode.A4 P)
    (a7 : SourceNode.A7 P tests) (no : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)
    (a15 : SourceNode.A15 L R no j) :
    {x ∈ R.states | 1 - no x = 1}.Subsingleton := by
  intro x hx y hy
  let _ : Nonempty R.states := ⟨x,hx.1⟩
  have small := (subsingleton_coe L.states).mp (one_state P tests a1 a4 a7)
  have face := small.image j
  rw [a15.2] at face
  exact face ⟨hx.1,sub_eq_self.mp hx.2⟩ ⟨hy.1,sub_eq_self.mp hy.2⟩

/-- The usual form for a specified binary yes effect in weight-one
coordinates. The family subspace rule supplies the omitted complement
for each complete binary readout. -/
theorem single_level_face (a1 : SourceNode.A1 (chart P tests)) (a4 : SourceNode.A4 P)
    (a7 : SourceNode.A7 P tests) (w e : Module.Dual ℝ W)
    (unit : ∀ x ∈ R.states, w x = 1) (j : V →ₗ[ℝ] W)
    (a15 : SourceNode.A15 L R (w - e) j) :
    {x ∈ R.states | e x = 1}.Subsingleton := by
  have agree : {x ∈ R.states | e x = 1} = {x ∈ R.states | 1 - (w - e) x = 1} := by
    ext x
    refine and_congr_right fun hx => ?_
    rw [LinearMap.sub_apply,unit x hx,sub_sub_cancel]
  rw [agree]
  exact unique_yes tests L R P a1 a4 a7 _ _ a15

end Face

end
end FromAxioms.OneLevel
