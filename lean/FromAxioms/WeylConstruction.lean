import FromAxioms.GramCompletion

/-!
# Constructing the Weyl operators from the Gaussian Gram kernel

The input is a total realization of a scalar positive kernel. No field
operators, exponentials of unbounded operators, commutation relations
or unitary translations of this realization are assumed.
-/
namespace FromAxioms.WeylConstruction
noncomputable section
open CyclicIsometry Complex
open scoped ComplexConjugate

variable {F H : Type*} [AddCommGroup F] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
  (C : F →+ F →+ ℂ)

def phase (f g : F) := exp ((C g f - C f g)/2)
def kernel (f g : F) := exp (-(C f f + C g g)/2 + C f g)

variable (symm : ∀ f g, C g f = conj (C f g))

include symm in
theorem phase_eq (f g : F) : phase C f g = exp (-I * (C f g).im) := by
  rw [phase,symm f g]
  have h := sub_conj (C f g)
  rw [ofReal_mul,ofReal_ofNat] at h
  congr 1
  linear_combination -h / 2

theorem cocycle (f g h : F) :
    phase C g h * phase C f (g+h) = phase C f g * phase C (f+g) h := by
  simp only [phase,← exp_add,map_add,AddMonoidHom.add_apply]
  congr 1
  ring

variable (a : F → H) (total : Total a) (gram : ∀ f g, inner ℂ (a f) (a g) = kernel C f g)

omit [CompleteSpace H] in
include symm gram in
theorem shift (f g h : F) :
    inner ℂ (a g) (a h) =
      inner ℂ (phase C f g • a (f+g)) (phase C f h • a (f+h)) := by
  rw [inner_smul_left,inner_smul_right,gram,gram,phase,← exp_conj,map_div₀,map_sub,
    map_ofNat,← symm,← symm]
  simp only [kernel,phase,← exp_add,map_add,AddMonoidHom.add_apply]
  congr 1
  ring

omit [AddCommGroup F] in
include total in
theorem determine {A B : H →L[ℂ] H} (agree : ∀ f, A (a f) = B (a f)) : A = B := by
  have h : (A-B).ker = ⊤ := full total (A-B).isClosed_ker
    (fun f => by rw [LinearMap.mem_ker]; exact sub_eq_zero.mpr (agree f))
  ext x
  have hx : x ∈ (A-B).ker := by rw [h]; trivial
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hx)

include symm total gram in
theorem vacuum :
    ∃ W : F → H →L[ℂ] H, W 0 = 1 ∧ (∀ f, star (W f) = W (-f)) ∧
      (∀ f g, W f * W g = exp (-I * (C f g).im) • W (f+g)) ∧
      (∀ f, inner ℂ (a 0) (W f (a 0)) = exp (-(C f f)/2)) ∧
      Total (fun f => W f (a 0)) := by
  choose U act using fun f => extension a (fun g => phase C f g • a (f+g))
    total (shift C symm a gram f)
  let W : F → H →L[ℂ] H := fun f => (U f).toContinuousLinearMap
  have apply (f g) : W f (a g) = phase C f g • a (f+g) := act f g
  have unit : W 0 = 1 := by
    apply determine a total
    intro g
    simp [apply,phase]
  have law (f g) : W f * W g = phase C f g • W (f+g) := by
    apply determine a total
    intro h
    change W f (W g (a h)) = phase C f g • W (f+g) (a h)
    rw [apply,map_smul,apply,apply,smul_smul,smul_smul,cocycle,add_assoc]
  have orbit (f) : W f (a 0) = a f := by simp [apply,phase]
  refine ⟨W,unit,?_,fun f g => by rw [law,phase_eq C symm],
    fun f => by rw [orbit,gram]; simp [kernel],by simpa only [orbit] using total⟩
  intro f
  have inv : W f * W (-f) = 1 := by
    rw [law,add_neg_cancel,unit]
    simp [phase]
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have h : W f (W (-f) x) = x := DFunLike.congr_fun inv x
  calc
    _ = inner ℂ (W f y) (W f (W (-f) x)) := by rw [h]
    _ = _ := (U f).inner_map_map _ _

end
end FromAxioms.WeylConstruction
