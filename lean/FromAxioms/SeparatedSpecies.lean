import FromAxioms.ProtocolModels
import FromAxioms.SourceAction

/-!
# Collision data cannot connect two unobserved sectors

Four equally energetic species, each with a distinct collision partner.
Both sectors source the same massless field. The tested pair has the
inverse-square force. All requested signals and both soft invariances
hold on every edge, yet the two sectors have different strengths.
-/
namespace FromAxioms.SeparatedSpecies
open Filter Topology SourceNode ModelOperations BitProtocols ProtocolModels
  PhysicalConsequences SourceLinks EnergyCoupling
noncomputable section

abbrev Species := Bool × Bool
def meet (i j : Species) := i.1 = j.1 ∧ i.2 ≠ j.2
def charge (i : Species) : ℝ := if i.1 then 2 else 1
def energy (_ : Species) : ℝ := 1

theorem partners (i : Species) : ∃ j, i ≠ j ∧ meet i j := by
  refine ⟨(i.1,!i.2),?_,rfl,?_⟩
  · intro h
    have eq : i.2 = !i.2 := congrArg Prod.snd h
    cases h₂ : i.2 <;> simp [h₂] at eq
  · simp

theorem separate : ¬ ConnectedSpecies meet := by
  have sector (i j : Species) (h : Relation.EqvGen meet i j) : i.1 = j.1 := by
    induction h with
    | rel i j hij => exact hij.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  intro h
  exact Bool.false_ne_true (sector _ _ (h (false,false) (true,true)))

def collision : SpinTwoDetector.Collision where
  A := 2
  B := 2
  k := 1
  angle := Real.pi/2
  posA := by norm_num
  posB := by norm_num
  moving := one_ne_zero
  deflect := by simp
  background := fun _ _ => 0
  regular := fun _ => continuousAt_const

def pair : StaticTest Unit Unit :=
  { NeutralTail.cube with
    bare := fun _ r => (r^2)⁻¹
    screened := fun _ _ r => (r^2)⁻¹ }

theorem observations : A23 pair ∧ A24 pair ∧ A25 pair ∧ A26 pair := by
  refine ⟨fun r _ => inv_nonneg.mpr (sq_nonneg _),?_,
    ⟨2,by decide,1,one_pos,1,one_pos,?_⟩,⟨1,one_pos,?_⟩⟩
  · exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  · intro r hr
    have hp : 0 < r := by linarith
    change 1 ≤ r^2 * |(r^2)⁻¹|
    rw [abs_of_pos (by positivity),mul_inv_cancel₀ (by positivity)]
  · intro b r _ _
    simp [pair,sq]

abbrev B : Module.End ℝ ℝ := 0

theorem stable : FiniteGap.Stable B := ⟨by intro x y; simp [B],fun _ => by simp [B]⟩

def field : RadialModes.Field B where
  U := fun _ => 1
  J := fun _ => 0
  slope := fun r _ => hasDerivAt_const r _
  equation := fun r _ => by simpa [B] using hasDerivAt_const r (0:ℝ)

theorem law : exact_force B field 1 pair 0 := by
  exact Eventually.of_forall fun r => by simp [field,pair,one_div]

theorem failure : ¬ universalEnergy B stable energy charge := by
  rintro ⟨r,_,_,h,_⟩
  have h₁ := h (false,false)
  have h₂ := h (true,false)
  norm_num [charge,energy,VacuumCurvature.residue,B,Submodule.starProjection_top] at h₁ h₂
  linarith

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}
  (d : Bit O) (a1 : A1 O) (a12 : A12 O)

include a12 in
theorem protocols : A19 (table d a1) ∧
    deflections charge meet d a1 (table d a1) ∧
    SourceAction.collisions d a1 (table d a1) B stable energy charge meet := by
  have eq (i j : Species) (h : meet i j) : charge i = charge j := by
    simp only [charge,h.1]
  refine ⟨invariant _ _,fun i j h => ⟨collision,(collision_iff d a1 a12 _ _ _).mpr
    (eq _ _ h)⟩,?_⟩
  intro i j h
  refine ⟨collision,(collision_iff d a1 a12 _ _ _).mpr ?_,
    (collision_iff d a1 a12 _ _ _).mpr ?_⟩ <;>
    simp only [normalized,energy,eq _ _ h]

include a12 in
theorem counterexample :
    A19 (table d a1) ∧ A23 pair ∧ A24 pair ∧ A25 pair ∧ A26 pair ∧
    StaticResponse pair charge ∧ CollisionTests charge meet ∧
    SourceAction.collisions d a1 (table d a1) B stable energy charge meet ∧
    (∀ i, ∃ j, i ≠ j ∧ meet i j) ∧ ¬ ConnectedSpecies meet ∧
    ¬ universalEnergy B stable energy charge := by
  obtain ⟨a19,model,tests⟩ := protocols d a1 a12
  obtain ⟨a23,a24,a25,a26⟩ := observations
  exact ⟨a19,a23,a24,a25,a26,static_response charge B stable field 1 pair 0 a24 law
    {(false,false)} (fun _ => 1) (by simp [field,charge]),
    collision_tests charge meet d a1 a12 _ a19 model,tests,partners,separate,failure⟩

end
end FromAxioms.SeparatedSpecies
