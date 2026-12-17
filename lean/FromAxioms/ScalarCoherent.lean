import FromAxioms.PatchTensor
import FromAxioms.WeylConstruction

/-!
# Exponential vectors in a bosonic Hilbert space

The n-particle entry is the n-fold pure tensor divided by √(n!).
Only the closed span of the chosen coherent vectors will enter the
representation. This automatically discards unused tensor directions.
-/
namespace FromAxioms.ScalarCoherent
noncomputable section
open NullPatch Complex CyclicIsometry
open scoped InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Sector (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) where
  space : Type
  [normed : NormedAddCommGroup space]
  [hilbert : InnerProductSpace ℂ space]
  power : H → space
  gram : ∀ x y, ⟪power x,power y⟫_ℂ = ⟪x,y⟫_ℂ ^ n

attribute [instance] Sector.normed Sector.hilbert

def sector (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (n : ℕ) → Sector H n
  | 0 => {space := ℂ, power := fun _ => 1, gram := fun _ _ => by simp}
  | n+1 =>
    let S := sector H n
    { space := Tensor S.space H
      power := fun x => (tensor S.space H).pair (S.power x) x
      gram := fun x y => by rw [(tensor _ _).gram,S.gram,pow_succ] }

def entry (x : H) (n : ℕ) : (sector H n).space :=
  (↑((Real.sqrt n.factorial)⁻¹) : ℂ) • (sector H n).power x

theorem entry_gram (x y : H) (n : ℕ) :
    ⟪entry x n,entry y n⟫_ℂ = ⟪x,y⟫_ℂ^n / (n.factorial:ℂ) := by
  rw [entry,entry,inner_smul_left,inner_smul_right,conj_ofReal,(sector H n).gram,
    ← mul_assoc,← sq,← ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),ofReal_inv,
    ofReal_natCast,div_eq_inv_mul]

theorem entry_norm (x : H) (n : ℕ) :
    ‖entry x n‖^2 = (‖x‖^2)^n/(n.factorial:ℝ) := by
  have e : (⟪x,x⟫_ℂ) = ↑(‖x‖^2) := by
    rw [inner_self_eq_norm_sq_to_K,ofReal_pow];rfl
  have h : (⟪entry x n,entry x n⟫_ℂ).re = ‖entry x n‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [← h,entry_gram,e,← ofReal_pow,← ofReal_natCast,← ofReal_div,ofReal_re]

abbrev Fock (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ↥(lp (fun n => (sector H n).space) 2)

def exponential (x : H) : Fock H := by
  refine ⟨entry x, (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr ?_⟩
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,entry_norm]
  exact Real.summable_pow_div_factorial _

theorem exponential_gram (x y : H) :
    ⟪exponential x,exponential y⟫_ℂ = exp ⟪x,y⟫_ℂ := by
  rw [lp.inner_eq_tsum,exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  exact tsum_congr (entry_gram x y)

def normalized (x : H) := exp (-⟪x,x⟫_ℂ/2) • exponential x

theorem gaussian (x y : H) :
    ⟪normalized x,normalized y⟫_ℂ =
      exp (-(⟪x,x⟫_ℂ + ⟪y,y⟫_ℂ)/2 + ⟪x,y⟫_ℂ) := by
  rw [normalized,normalized,inner_smul_left,inner_smul_right,exponential_gram,
    ← exp_conj,map_div₀,map_neg,map_ofNat,inner_conj_symm,← exp_add,← exp_add]
  congr 1
  ring

variable {I : Type} (v : I → H)
def space := (Submodule.span ℂ (Set.range v)).topologicalClosure

instance complete [CompleteSpace H] : CompleteSpace (space v) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def embed (i : I) : space v :=
  ⟨v i,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)⟩

theorem total : Total (embed v) := by
  intro w hw
  have h : (space v : Set H) ⊆ {x | ⟪x,w.val⟫_ℂ = 0} := by
    apply closure_minimal _ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    intro x hx
    change x ∈ Submodule.span ℂ (Set.range v) at hx
    change ⟪x,w.val⟫_ℂ = 0
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact hw i
    | zero => rw [inner_zero_left]
    | add _ _ _ _ a b => rw [inner_add_left,a,b,zero_add]
    | smul _ _ _ h => rw [inner_smul_left,h,mul_zero]
  exact Subtype.ext (inner_self_eq_zero.mp (h w.property))

end
end FromAxioms.ScalarCoherent
