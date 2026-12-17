import FromAxioms.SliceLinear

/-!
# Multilinear operators on spatial profiles

Use the range of time restriction with its inherited weighted supremum
norm. An algebraic right inverse chooses representatives. All estimates
and all Euclidean values depend only on the restriction.
-/
namespace FromAxioms.SliceMaps
open BulkDistribution (Test)
open SliceSections (sectionAt)
open SliceChain SliceTube
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open HeatWords (domain)
open Filter Topology
noncomputable section
variable {ι : Type} {k : ℕ} {t : ℝ} {ht : Weak t}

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
    rw [if_neg p]
    have q (a : j < k) : (⟨j,a⟩ : Fin k) ≠ i := fun e => p (congrArg Fin.val e.symm)
    simp [word, Function.update_of_ne (q _)]
  rw [h,List.set_eq_take_append_cons_drop,if_pos (by rw [length]; exact i.isLt)]

variable [Fintype ι] (A : Model ht)

def multi (b : Fin k → Option ι) {z : ι → ℂ} (p : z ∈ domain ι) :
    MultilinearMap ℝ (fun _ : Fin k => Spatial) (K A) where
  toFun f := V A (word b f) z
  map_update_add' := by
    intro _ f i x y
    rw [update,update,update,map_add]
    exact SliceLinear.add A _ _ _ _ _ p
  map_update_smul' := by
    intro _ f i c x
    rw [update,update,map_smul,← Complex.coe_smul]
    exact SliceLinear.smul A _ _ _ (map_smul (sectionAt 0) c (choose x)) p

theorem bound (k : ℕ) :
    ∃ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Fin k → Option ι) (z : ι → ℂ) (y : ℝ),
      0 < y → y ≤ 1 → (∀ i, y ≤ -(z i).im) →
      ∀ f, ‖V A (word b f) z‖ ≤ B * (1+‖z‖)^d / y^d * ∏ i, ‖f i‖ := by
  obtain ⟨d,B,h,w⟩ := SliceLinear.growth (ι := ι) A k
  refine ⟨d,B,h,fun b z y p q r f => ?_⟩
  have a := w (word b f) (length _ _) z y p q r
  rw [factors] at a
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact a.trans_eq (by ring)

theorem control (b : Fin k → Option ι) {z : ι → ℂ} (p : z ∈ domain ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖multi A b p f‖ ≤ C * ∏ i, ‖f i‖ := by
  obtain ⟨d,B,h,w⟩ := bound (ι := ι) A k
  obtain ⟨y,a,c,r⟩ := FiniteTube.depth p
  exact ⟨_,by positivity,w b z y a c (fun i => (r i).le)⟩

def operator (b : Fin k → Option ι) {z : ι → ℂ} (p : z ∈ domain ι) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Spatial) (K A) :=
  MultilinearMap.mkContinuous (𝕜 := ℝ) (E := fun _ : Fin k => Spatial) (G := K A)
    (multi A b p) (control A b p).choose (control A b p).choose_spec.2

theorem apply (b : Fin k → Option ι) {z : ι → ℂ} (p : z ∈ domain ι) (f : Fin k → Spatial) :
    operator A b p f = V A (word b f) z := rfl

end
end FromAxioms.SliceMaps
