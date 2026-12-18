import math.FieldTransport
import math.WickPairing

/-!
# Vacuum correlations on the algebraic symmetric algebra

The incoming covectors and outgoing vectors may be independent. The
two-point function need not be symmetric or positive. The ordered
pairings are the same ones used for the finite-mode Fock vacuum.
-/
namespace Theory.FieldPolynomials
noncomputable section
open SymmetricAlgebra Filter Topology

variable {I J V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem lower_field (u w : Module.Dual ℂ V) (v : V) (p : Poly V) :
    lower u (field w v p) = u v • p + field w v (lower u p) := by
  have h := bracket (lower u) (lower w) 0 (by intro z; simp) p
  simp only [Derivation.zero_apply, sub_eq_zero] at h
  simp only [apply_field,map_add,Derivation.leibniz,smul_eq_mul,lower_generator,
    Algebra.smul_def,h]
  ring

variable (a : I → Module.Dual ℂ V) (v : I → V)

/-- The product acts on the rightmost state first. -/
def word (l : List I) : Module.End ℂ (Poly V) :=
  (l.map fun i => field (a i) (v i)).prod

theorem word_cons (i : I) (l : List I) :
    word a v (i :: l) = field (a i) (v i) * word a v l := rfl

theorem word_append (p l : List I) : word a v (p ++ l) = word a v p * word a v l := by
  simp [word]

def moment (l : List I) : ℂ := vacuum (word a v l 1)

theorem moment_nil : moment a v [] = 1 := map_one vacuum

theorem moment_two (i j : I) : moment a v [i,j] = a i (v j) :=
  two_point (a i) (a j) (v i) (v j)

private theorem contract_word (i : I) (p l : List I) :
    vacuum (word a v p (lower (a i) (word a v l 1))) =
      FreeField.contract (fun x y => a x (v y)) i (moment a v) p l := by
  induction l generalizing p with
  | nil => simp [word,FreeField.contract]
  | cons j l ih =>
    rw [word_cons,Module.End.mul_apply,lower_field,map_add,map_smul,map_add,map_smul,
      smul_eq_mul,FreeField.contract,← ih,word_append]
    unfold moment
    rw [word_append]
    rfl

theorem moment_rec (i : I) (l : List I) :
    moment a v (i :: l) = FreeField.contract (fun x y => a x (v y)) i (moment a v) [] l := by
  rw [← contract_word]
  change vacuum (field (a i) (v i) (word a v l 1)) = vacuum (lower (a i) (word a v l 1))
  simp [apply_field,vacuum,algebraMapInv_ι]

/-- Wick's ordered pairing rule, with no finiteness hypothesis on the modes. -/
theorem moment_wick (l : List I) :
    moment a v l = FreeField.wick (fun i j => a i (v j)) l :=
  (FreeField.pair_eq (moment_nil a v) (moment_rec a v) _ _ le_rfl).symm

theorem moment_four (i j k m : I) :
    moment a v [i,j,k,m] =
      a i (v j) * a k (v m) + a i (v k) * a j (v m) + a i (v m) * a j (v k) := by
  simp [moment_rec a v i,FreeField.contract,moment_two,add_assoc]

/-- A change of labels can also change the ambient one-particle space. -/
theorem moments_iff (b : J → Module.Dual ℂ W) (w : J → W) (g : I → J) :
    (∀ l, moment b w (l.map g) = moment a v l) ↔
    ∀ i j, b (g i) (w (g j)) = a i (v j) := by
  constructor
  · intro h i j
    simpa only [List.map_cons,List.map_nil,moment_two] using h [i,j]
  · intro h l
    rw [moment_wick,moment_wick,FreeField.wick_map]
    exact congrArg (fun B => FreeField.wick B l) (funext fun i => funext (h i))

/-- Convergence on pairs controls every finite correlation, even for
approximations on different one-particle spaces. -/
theorem moment_limit {ι : Type*} {u : Filter ι}
    {X : ι → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module ℂ (X n)]
    (b : (n : ι) → I → Module.Dual ℂ (X n)) (w : (n : ι) → I → X n)
    (h : ∀ i j, Tendsto (fun n => b n i (w n j)) u (𝓝 (a i (v j)))) (l : List I) :
    Tendsto (fun n => moment (b n) (w n) l) u (𝓝 (moment a v l)) := by
  simp_rw [moment_wick]
  exact FreeField.wick_limit (A := fun n i j => b n i (w n j)) h l

/-- Inserting a commutator anywhere removes the two fields and leaves
the scalar antisymmetric part of the two-point function. -/
theorem moment_exchange (i j : I) (p l : List I) :
    moment a v (p ++ i :: j :: l) - moment a v (p ++ j :: i :: l) =
      (a i (v j) - a j (v i)) * moment a v (p ++ l) := by
  simp only [moment,word_append,word_cons,Module.End.mul_apply]
  rw [← map_sub,← map_sub,commutator,map_smul,map_smul,smul_eq_mul]

theorem moment_zero {i : I} (h : field (a i) (v i) = 0) (p l : List I) :
    moment a v (p ++ i :: l) = 0 := by
  simp [moment,word_append,word_cons,h]

private theorem contract_vanishes (i : I) (p l : List I)
    (h : ∀ s : List I, s.length + 1 = p.length + l.length → moment a v s = 0) :
    FreeField.contract (fun x y => a x (v y)) i (moment a v) p l = 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    rw [FreeField.contract,h (p ++ l) (by simp [add_assoc]),mul_zero,zero_add]
    apply ih
    intro s hs
    apply h
    simp only [List.length_append,List.length_nil,List.length_cons] at hs ⊢
    omega

theorem odd_moment (l : List I) (h : Odd l.length) : moment a v l = 0 := by
  generalize hn : l.length = n at *
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    obtain ⟨k,hk⟩ := h
    cases l with
    | nil => simp only [List.length_nil] at hn; omega
    | cons i l =>
      rw [moment_rec]
      apply contract_vanishes
      intro s hs
      simp only [List.length_nil,zero_add,List.length_cons] at hs hn
      exact ih s.length (by omega) s rfl ⟨k-1,by omega⟩

end
end Theory.FieldPolynomials
