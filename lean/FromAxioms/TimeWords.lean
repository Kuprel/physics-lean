import FromAxioms.TimeGram
import FromAxioms.WightmanDomain

/-!
# Real-time moments and the positive form on words

The field symbols are real Schwartz tests on the plane. Their complex
linear combinations act on the complex word domain. Positivity is a
norm identity in the interacting scalar representation.
-/
namespace FromAxioms.TimeWords
open WightmanDomain SectionDecay
open ScalarHamiltonian (K vacuum)
open BulkDistribution (Test)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht) {k : ℕ}

def packed (s : Σ n, Tests n) : K A := TimeVectors.vector A s.1 s.2

def word (u : List Test) := packed A (List.equivSigmaTuple u)

theorem tensor (F : Tests k) : word A (List.ofFn F) = TimeVectors.vector A k F :=
  congrArg (packed A) (List.equivSigmaTuple.apply_symm_apply ⟨k,F⟩)

theorem cons (f : Test) (u : List Test) :
    word A (f::u) = TimeVectors.vector A (u.length+1) (Fin.cons f u.get) := by
  rw [← tensor,List.ofFn_succ]
  simp

theorem empty : word A [] = vacuum A := TimeGram.empty A (List.get ([] : List Test))

def W (u : List Test) : ℂ := ⟪vacuum A,word A u⟫_ℂ

theorem normalized : W A [] = 1 := by
  rw [W,empty,ComplexOrbit.vacuum]
  rfl

theorem continuous (k : ℕ) : Continuous (fun F : Tests k => W A (List.ofFn F)) := by
  simp only [W,tensor]
  exact continuous_const.inner (map_continuous (TimeVectors.vector A k))

theorem gram (u v : List Test) :
    ⟪word A u,word A v⟫_ℂ = W A (u.reverse ++ v) := by
  have e := (TimeGram.gram A u.get v.get).symm
  rw [← tensor,← tensor,← tensor,TimeGram.pair,List.ofFn_fin_append,TimeBlocks.reverse_list,
    List.ofFn_get,List.ofFn_get] at e
  exact e

def j := Finsupp.linearCombination ℂ (word A)

theorem single (u : List Test) : j A (ket u) = word A u := by
  simp [j,ket,Finsupp.linearCombination_single]

theorem form (x y : Words Test) :
    ⟪j A x,j A y⟫_ℂ = WightmanDomain.form (W A) x y := by
  induction x using WightmanDomain.induction with
  | zero => simp
  | add x z h k => rw [map_add,inner_add_left,h,k,map_add,LinearMap.add_apply]
  | smul a x h =>
    rw [map_smul]
    refine (inner_smul_left (j A x) (j A y) a).trans ?_
    rw [h,map_smulₛₗ,LinearMap.smul_apply]
    rfl
  | word u =>
    induction y using WightmanDomain.induction with
    | zero => simp
    | add y z h k => rw [map_add,inner_add_right,h,k,map_add]
    | smul a y h =>
      rw [map_smul]
      refine (inner_smul_right (j A (ket u)) (j A y) a).trans ?_
      rw [h,map_smul]
      rfl
    | word v =>
      rw [single,single,gram]
      simp [ket,entry]

def moments : Moments Test where
  W := W A
  unit := normalized A
  positive x := by
    rw [← form]
    exact ⟨inner_self_nonneg (𝕜 := ℂ) (x := j A x),inner_self_im (𝕜 := ℂ) (j A x)⟩

theorem insert (l r : List Test) (f : Test) :
    W A (l ++ f::r) = ⟪word A l.reverse,TimeVectors.vector A (r.length+1) (Fin.cons f r.get)⟫_ℂ := by
  rw [← cons,gram,List.reverse_reverse]

theorem multilinear : WightmanDomain.Multilinear (moments A) := by
  constructor
  · intro l r f g
    change W A _ = W A _ + W A _
    have h := (TimeVectors.vector A (r.length+1)).toMultilinearMap.cons_add r.get f g
    simp only [insert]
    exact (congrArg (inner ℂ (word A l.reverse)) h).trans (inner_add_right _ _ _)
  intro l r a f
  change W A _ = a • W A _
  have h := (TimeVectors.vector A (r.length+1)).toMultilinearMap.cons_smul r.get a f
  simp only [insert]
  refine (congrArg (inner ℂ (word A l.reverse)) h).trans ?_
  rw [← Complex.coe_smul,inner_smul_right,← Complex.coe_smul,smul_eq_mul]
  rfl

end
end FromAxioms.TimeWords
