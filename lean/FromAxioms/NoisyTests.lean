import FromAxioms.TestCones

/-!
# Separating tests with valid odds can miss an invalid conditional state

The two answers to a noisy bit test have probabilities (2/3, 1/3)
and (1/3, 2/3). They distinguish weighted preparations. Modify the
classical table by adding its 00 entry times the matrix [1,-1;-1,1].
Both marginals survive, as does every accessible probability. The
product of two zero outcomes is no longer attainable.
-/
namespace FromAxioms.NoisyTests
open StateCount Apart Products TestCones Set
open scoped TensorProduct
noncomputable section

abbrev Bit := classicalSystem 2
abbrev Joint := classicalSystem (2*2)
abbrev V := Bit.Space
abbrev t₀ := classicalTomography 2 2

def test (a b : ℝ) : Module.Dual ℝ V := a • readAt 0 + b • readAt 1

theorem test_apply (a b : ℝ) (x) : test a b x = a * readAt 0 x + b * readAt 1 x := rfl

def choices : Tests Bit := {test (2/3) (1/3),test (1/3) (2/3)}

theorem total (x : V) : (mass 2).total x = readAt 0 x + readAt 1 x := by
  rw [mass_apply,Fin.sum_univ_two]; rfl

def noisy : TestsFor Bit where
  tests := choices
  total := (mass 2).total
  valid := by
    rintro _ (rfl|rfl) x hx <;> rw [test_apply] <;>
      exact add_nonneg (mul_nonneg (by norm_num) (hx 0)) (mul_nonneg (by norm_num) (hx 1))
  complement := by
    rintro _ (rfl|rfl)
    · right
      apply LinearMap.ext
      intro x
      rw [LinearMap.sub_apply,total,test_apply,test_apply]; ring
    · left
      apply LinearMap.ext
      intro x
      rw [LinearMap.sub_apply,total,test_apply,test_apply]; ring
  separates := by
    intro x _ y _ he
    have ha := he (test (2/3) (1/3)) (Or.inl rfl)
    have hb := he (test (1/3) (2/3)) (Or.inr rfl)
    simp only [test_apply] at ha hb
    apply (classicalEquiv 2).injective
    funext i
    change readAt i x = readAt i y
    fin_cases i <;> norm_num <;> linarith

def entry (i j : Fin 2) : Module.Dual ℝ Joint.Space :=
  read (finProdFinEquiv (i,j))

theorem original (z : Joint.Space) (i j : Fin 2) :
    readAt j (slice (t₀.table z) (readAt i)) = entry i j z :=
  classical_slice z i j

def d : V := outcome 0 - outcome 1

def perturb : Joint.Space →ₗ[ℝ] V ⊗[ℝ] V :=
  t₀.table + (LinearMap.toSpanSingleton ℝ _ (d ⊗ₜ[ℝ] d)) ∘ₗ entry 0 0

theorem conditional (z : Joint.Space) (e : Module.Dual ℝ V) :
    slice (perturb z) e = slice (t₀.table z) e + entry 0 0 z • e d • d := by
  change slice (t₀.table z + entry 0 0 z • (d ⊗ₜ[ℝ] d)) e = _
  simp only [slice,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rfl

theorem perturbed_entry (z : Joint.Space) (i j : Fin 2) :
    readAt j (slice (perturb z) (readAt i)) =
      entry i j z + entry 0 0 z * (readAt i d * readAt j d) := by
  rw [conditional,map_add,original,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem diagonal (z : Joint.Space) (i : Fin 2) :
    readAt i (slice (perturb z) (readAt i)) = entry i i z + entry 0 0 z := by
  rw [perturbed_entry]
  fin_cases i <;> norm_num [d,read_outcome]

def tomography : LocalTomography Bit Bit Joint where
  table := perturb
  separates := by
    intro x hx y hy he
    have h := congrArg (fun t => readAt 0 (slice t (readAt 0))) he
    change readAt 0 (slice (perturb x) _) = readAt 0 (slice (perturb y) _) at h
    rw [diagonal,diagonal] at h
    have he' : entry 0 0 x = entry 0 0 y := by linarith
    apply t₀.separates hx hy
    change t₀.table x + entry 0 0 x • (d ⊗ₜ[ℝ] d) = t₀.table y + entry 0 0 y • (d ⊗ₜ[ℝ] d) at he
    rw [he'] at he
    exact add_right_cancel he

theorem compatible : Compatible tomography (mass 2) (mass 2) noisy.tests := by
  intro x hx y hy
  obtain ⟨z,hz,he⟩ := (classicalTables 2 2).prepare x hx.1 y hy.1
  change t₀.table z = _ at he
  have hd : (mass 2).total d = 0 := by norm_num [total,d,read_outcome]
  refine ⟨z,hz,fun e _ => ?_,?_⟩
  · change (mass 2).total (slice (perturb z) e) = _
    rw [conditional,he,slice_product,map_add,map_smul,map_smul,map_smul,hy.2,hd]
    simp
  · change slice (perturb z) (mass 2).total = _
    rw [conditional,he,slice_product,hx.2,hd]
    simp

def labs := labs_of_compatible tomography (mass 2) (mass 2) noisy.tests compatible
  (classical_nonempty 2 (by decide)) (classical_nonempty 2 (by decide))

theorem no_products : ¬ ProductPreparations tomography := by
  intro h
  obtain ⟨z,hz,he⟩ := h _ (outcome_mem 0) _ (outcome_mem 0)
  change perturb z = _ at he
  have h0 := diagonal z 0
  have h1 := diagonal z 1
  rw [he,slice_product,map_smul] at h0 h1
  norm_num [read_outcome] at h0 h1
  have hp : 0 ≤ entry 1 1 z := hz _
  linarith

theorem no_conditioning : ¬ Conditions tomography (mass 2) noisy.tests :=
  fun h => no_products (products_of_separate_labs _ _ _ _ noisy.separates h
    (classical_compact 2) (classical_closed _) labs)

theorem formula (z : Joint.Space) (a b c f : ℝ) :
    test c f (slice (perturb z) (test a b)) =
    c * (a * entry 0 0 z + b * entry 1 0 z) +
    f * (a * entry 0 1 z + b * entry 1 1 z) + entry 0 0 z * ((a-b)*(c-f)) := by
  rw [conditional,map_add,map_smul,map_smul]
  simp only [test,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    original,smul_eq_mul,d,map_sub,read_outcome]
  norm_num
  ring

theorem legal_odds : Odds tomography noisy.tests noisy.tests := by
  intro z hz
  have pos (i j : Fin 2) : 0 ≤ entry i j z := hz _
  change ∀ e ∈ choices, ∀ f ∈ choices, 0 ≤ f (slice (perturb z) e)
  rintro _ (rfl|rfl) _ (rfl|rfl) <;> rw [formula] <;>
    linarith [pos 0 0,pos 0 1,pos 1 0,pos 1 1]

theorem separation_insufficient :
    Nonempty (SeparateLabs tomography (mass 2) (mass 2) noisy.tests
      (base (mass 2)) (base (mass 2))) ∧
    Separates noisy.tests ∧ CompactBase (mass 2) ∧ ClosedCone Joint ∧
    Odds tomography noisy.tests noisy.tests ∧ ¬ Conditions tomography (mass 2) noisy.tests ∧
    ¬ ProductPreparations tomography ∧ ¬ Complete noisy.tests :=
  ⟨⟨labs⟩,noisy.separates,classical_compact 2,classical_closed _,legal_odds,no_conditioning,
    no_products,fun h => no_conditioning (conditioning tomography noisy noisy h legal_odds)⟩

end
end FromAxioms.NoisyTests
