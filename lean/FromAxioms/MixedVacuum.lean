import FromAxioms.FieldRealization
import FromAxioms.VacuumCurvature

/-!
# One vacuum with both a static pole and a massive response

The potential is flat in the first coordinate and quadratic in the
second. The same Hessian supplies the static long-range test and the
massive sector used for the action. Coupling the first coordinate to
total energy is an explicit model choice.
-/
namespace FromAxioms.MixedVacuum
open VacuumCurvature FiniteGap MassiveExpansion FieldRealization
  ModelOperations TransitionMeter ProbeModels SoftDetector
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 2)
def coord : Space →L[ℝ] ℝ := EuclideanSpace.proj 1
def potential (x : Space) := (coord x)^2
def light : Space := EuclideanSpace.single 0 1
def heavyAxis : Space := EuclideanSpace.single 1 1

theorem smooth : ContDiff ℝ 2 potential := coord.contDiff.pow 2
theorem minimum : vacuum potential := by intro x; simp [potential,sq_nonneg]

theorem hessian (x y : Space) : inner ℝ (mass potential x) y = 2 * coord x * coord y := by
  rw [pair]
  have e : fderiv ℝ potential = fun p => (2 * coord p) • coord := by
    funext p
    unfold potential
    simpa only [Nat.reduceSub,pow_one,two_smul,two_mul] using
      (coord.hasFDerivAt (x := p) |>.pow 2).fderiv
  rw [e,((coord.hasFDerivAt.const_mul 2).smul_const coord).fderiv]
  rfl

theorem light_kernel : mass potential light = 0 := by
  apply ext_inner_right ℝ
  intro y
  rw [hessian,inner_zero_left]
  have h : coord light = 0 := by
    change EuclideanSpace.single (0 : Fin 2) (1:ℝ) 1 = 0
    simp
  simp [h]

theorem heavy_mode : mass potential heavyAxis = (2:ℝ) • heavyAxis := by
  apply ext_inner_right ℝ
  intro y
  rw [hessian,real_inner_smul_left]
  have h : coord heavyAxis = 1 := by
    change EuclideanSpace.single (1 : Fin 2) (1:ℝ) 1 = 1
    simp
  rw [h,mul_one,heavyAxis,EuclideanSpace.inner_single_left]
  simp
  rfl

theorem stability : Stable (mass potential) := stable _ smooth minimum

def massive : Massive (mass potential) :=
  ⟨mass potential heavyAxis,preserves _ stability _⟩

theorem active : massive ≠ 0 := by
  intro hz
  have e : mass potential heavyAxis = 0 := congrArg Subtype.val hz
  rw [heavy_mode] at e
  have h : heavyAxis ≠ 0 := by simp [heavyAxis]
  exact (smul_ne_zero two_ne_zero h) e

/-- The static response has an exact inverse-square term and a
bounded massive part. Here k denotes squared spatial momentum. -/
def source (e c : ℝ) : Space := e • light + c • heavyAxis
def solution (e c k : ℝ) : Space := (e/k) • light + (c/(2+k)) • heavyAxis

theorem solve (e c : ℝ) {k : ℝ} (hk : 0 < k) :
    mass potential (solution e c k) + k • solution e c k = source e c := by
  have h₁ : k * (e/k) = e := mul_div_cancel₀ _ hk.ne'
  have h₂ : (2+k) * (c/(2+k)) = c := mul_div_cancel₀ _ (by positivity)
  rw [solution,source,map_add,map_smul,map_smul,light_kernel,heavy_mode,smul_zero,
    zero_add,smul_add,smul_smul,smul_smul,h₁,smul_smul]
  rw [add_left_comm,← add_smul,show c/(2+k) * 2 + k * (c/(2+k)) = c by linarith]

theorem long_range (e c : ℝ) : pole (mass potential) (source e c) ↔ e ≠ 0 := by
  rw [coupling _ stability]
  constructor
  · rintro ⟨z,hz,hn⟩ rfl
    have he := stability.symmetric z heavyAxis
    rw [hz,inner_zero_left,heavy_mode,real_inner_smul_right] at he
    have : inner ℝ z heavyAxis = 0 := by linarith
    simp [source,real_inner_smul_right,this] at hn
  · intro ne
    refine ⟨light,light_kernel,?_⟩
    simp [light,source,heavyAxis,EuclideanSpace.inner_single_left,ne]

/-- The heavy source itself has no pole, and any nonzero energy in
the light coordinate has one irrespective of the heavy source. -/
theorem leading_gravity_matter_action :
    Response (mass potential) stability ∧
    (∀ e c, pole (mass potential) (source e c) ↔ e ≠ 0) ∧
    (∀ e c k, 0 < k → mass potential (solution e c k) + k • solution e c k = source e c) ∧
    massive ≠ 0 ∧ law (FiniteGap.sector (mass potential) stability) (sources massive) := by
  obtain ⟨D,_,_,_⟩ := ProbeModels.concrete
  have h := construct D 1
  exact ⟨response _ stability,long_range,fun e c _ hk => solve e c hk,active,
    MassiveExpansion.leading_gravity_matter_action D _ stability _
      (m := 1) one_pos ((compatible _ _ _).mp h.1) ((compatible _ _ _).mp h.2) symmetries⟩

end
end FromAxioms.MixedVacuum
