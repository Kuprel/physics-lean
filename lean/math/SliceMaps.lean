import math.SliceLinear

/-!
# Multilinear operators on spatial profiles

Use the range of time restriction with its inherited weighted supremum
norm. An algebraic right inverse chooses representatives. All estimates
and all Euclidean values depend only on the restriction.
-/
namespace Theory.SliceMaps
open BulkDistribution (Test)
open SliceSections (sectionAt)
open SliceChain SliceTube

open HeatWords (domain)
open Filter Topology
noncomputable section
variable {ι : Type} {k : ℕ} {t : ℝ}

abbrev Spatial := ↥(LinearMap.range (sectionAt 0))

def restrict (s : ℝ) : Test →ₗ[ℝ] Spatial :=
  (sectionAt s).codRestrict _ (fun f => ⟨_,SliceSections.move s f⟩)

theorem restrict_apply (s : ℝ) (f : Test) : (restrict s f).val = sectionAt s f := rfl

theorem continuous : Continuous (fun x : ℝ × Test => restrict x.1 x.2) :=
  SliceSections.joint.subtype_mk _

theorem decay (s : ℝ) (f : Test) :
    ‖restrict s f‖ ≤ BulkDistribution.weight s * BulkDistribution.size f :=
  SliceSections.decay _ _

private theorem has_section :
    ∃ r : Spatial →ₗ[ℝ] Test, (sectionAt 0).rangeRestrict.comp r = LinearMap.id := by
  let _ : Module.Projective ℝ Spatial :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace ℝ Spatial)
  exact LinearMap.exists_rightInverse_of_surjective (sectionAt 0).rangeRestrict
    (sectionAt 0).range_rangeRestrict

def choose : Spatial →ₗ[ℝ] Test := Classical.choose has_section

theorem section_choose (g : Spatial) : sectionAt 0 (choose g) = g.val := by
  exact congrArg Subtype.val (LinearMap.congr_fun (Classical.choose_spec has_section) g)

theorem representative (g : Spatial) (x : ℝ) :
    choose g (0,x) = BulkDistribution.weight x * g.val x := by
  rw [← SliceSections.read 0 (choose g) x,section_choose]

def word (b : Fin k → Option ι) (f : Fin k → Spatial) : Word ι :=
  List.ofFn fun i => (b i, choose (f i))

theorem length (b : Fin k → Option ι) (f : Fin k → Spatial) : (word b f).length = k :=
  List.length_ofFn

theorem factors (b : Fin k → Option ι) (f : Fin k → Spatial) :
    SliceLinear.factors (word b f) = ∏ i, ‖f i‖ := by
  rw [SliceLinear.factors,word,List.map_ofFn,Fin.prod_ofFn]
  simp only [Function.comp_apply,SliceLinear.weight,section_choose]
  rfl

theorem update [DecidableEq (Fin k)] (b : Fin k → Option ι) (f : Fin k → Spatial)
    (i : Fin k) (x : Spatial) :
    word b (Function.update f i x) =
      (word b f).take i.val ++ (b i,choose x) :: (word b f).drop (i.val+1) := by
  have h : word b (Function.update f i x) = (word b f).set i.val (b i,choose x) := by
    apply List.ext_getElem (by simp [length])
    intro j h₁ h₂
    rw [List.getElem_set]
    by_cases p : i.val = j
    · subst j
      simp [word]
    rw [ite_eq_right p]
    have q (a : j < k) : (⟨j,a⟩ : Fin k) ≠ i := fun e => p (congrArg Fin.val e.symm)
    simp [word, Function.update_of_ne (q _)]
  rw [h,List.set_eq_take_append_cons_drop,ite_eq_left (by rw [length]; exact i.isLt)]

end
end Theory.SliceMaps
