import math.GaugeCurvature

/-!
# Internal indices in the leading action

Use the infinitesimal action of the complexified gauge algebra on
fundamental and adjoint indices. The scalar part of a matrix acts
trivially by commutators, so the test extends from sl(n) to gl(n).
The two special unitary factors act independently.
-/
namespace Theory.InternalContractions
open Matrix GaugeCurvature
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Mat (I : Type*) := Matrix I I ℂ
def E (i j : I) : Mat I := single i j 1

private theorem left_entry (i j k l : I) (X : Mat I) :
    (E i j * X) k l = if i=k then X j l else 0 := by
  simp [E,Matrix.mul_apply,single_apply,ite_and,ite_mul]

private theorem right_entry (i j k l : I) (X : Mat I) :
    (X * E i j) k l = if j=l then X k i else 0 := by
  simp [E,Matrix.mul_apply,single_apply,ite_and,mul_ite]

/-- Fundamental and dual-fundamental indices have just the evaluation
pairing, with an arbitrary coefficient on the spectator indices. -/
theorem fundamental [Nontrivial I] (K : Mat I) :
    (∀ i j, i ≠ j → K * E i j = E i j * K) ↔ ∃ c : ℂ, K = c • (1 : Mat I) := by
  constructor
  · intro h
    obtain ⟨o⟩ := (inferInstance : Nonempty I)
    refine ⟨K o o,?_⟩
    have row (i j l : I) (hij : i ≠ j) : K j l = if j=l then K i i else 0 := by
      simpa [left_entry,right_entry] using
        congrArg (fun X : Mat I => X i l) (h i j hij).symm
    ext j l
    obtain ⟨i,hi⟩ := exists_ne j
    have diag : K i i = K o o := by
      by_cases ho : o=i
      · rw [ho]
      · simpa using row o i i ho
    simp [row i j l hi,diag,Matrix.one_apply]
  · rintro ⟨c,rfl⟩ i j _
    simp

private theorem unit_mul (i j k l : I) :
    E i j * E k l = if j=k then E i l else 0 := by
  by_cases h : j = k
  · subst k
    simp [E,single_mul_single_same]
  · simp [E,h,single_mul_single_of_ne _ _ _ _ h]

private theorem expand (L : Mat I →ₗ[ℂ] ℂ) (Y : Mat I) (c d : ℂ)
    (h : ∀ i j, L (E i j) = c * Y j i + if i=j then d else 0) (X : Mat I) :
    L X = c * (X*Y).trace + d * X.trace := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add P Q hp hq =>
    rw [map_add,add_mul,trace_add,trace_add,hp,hq]
    ring
  | h_std_basis i j x =>
    rw [show single i j x = x • E i j by simp [E,smul_single],map_smul,h,
      smul_mul_assoc,trace_smul,trace_smul]
    by_cases hij : i=j <;> simp [E,trace_single_mul,hij] <;> ring


/-- Fixing the indices of a second, independently gauged factor
leaves an invariant functional on the first. It vanishes on sl(n),
so there is no mixed quadratic gauge coupling to a simple factor. -/
theorem no_mixing (L : Mat I →ₗ[ℂ] ℂ) (h : ∀ X Y, L (comm X Y) = 0)
    (X : Mat I) (ht : X.trace = 0) : L X = 0 := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    rw [show X = 0 from Subsingleton.elim _ _,map_zero]
  | inr hi =>
    obtain ⟨o⟩ := hi
    have col (i j : I) : L (E i j) = 0 * (0 : Mat I) j i + if i=j then L (E o o) else 0 := by
      by_cases hij : i=j
      · subst j
        simpa [GaugeCurvature.comm,unit_mul,sub_eq_zero] using h (E i o) (E o i)
      · simpa [GaugeCurvature.comm,unit_mul,hij,Ne.symm hij] using h (E i i) (E i j)
    simp [expand L 0 0 _ col X,ht]

abbrev Form (I : Type*) [Fintype I] := Mat I →ₗ[ℂ] Mat I →ₗ[ℂ] ℂ
def invariant (B : Form I) :=
  (∀ X Y, B X Y = B Y X) ∧ ∀ X Y Z, B (comm X Y) Z + B Y (comm X Z) = 0

variable {B : Form I}

private theorem off (h : invariant B) {i j : I} (hij : i ≠ j) (k l : I) :
    B (E i j) (E k l) = if j=k ∧ i=l then B (E i j) (E j i) else 0 := by
  by_cases hil : i=l
  · by_cases hjk : j=k
    · subst k l
      simp
    · have p := h.2 (E j j) (E i j) (E k l)
      subst l
      simpa [GaugeCurvature.comm,unit_mul,hij,hij.symm,hjk] using p
  · have p := h.2 (E i i) (E i j) (E k l)
    by_cases hik : i=k
    · subst k
      simpa [GaugeCurvature.comm,unit_mul,hij.symm,hil,Ne.symm hil] using p
    · simpa [GaugeCurvature.comm,unit_mul,hij.symm,hil,Ne.symm hil,hik] using p

private theorem extract (h : invariant B) {i j : I} (hij : i ≠ j) (Z : Mat I) :
    B (E i j) Z = B (E i j) (E j i) * Z j i := by
  induction Z using Matrix.induction_on' with
  | h_zero => simp
  | h_add P Q hp hq => rw [map_add,Matrix.add_apply,hp,hq,mul_add]
  | h_std_basis k l x =>
    rw [show single k l x = x • E k l by simp [E,smul_single],map_smul,off h hij]
    simp [E,single_apply,eq_comm (a := k) (b := j),eq_comm (a := l) (b := i),
      mul_ite,mul_comm]

private theorem row (h : invariant B) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) :
    B (E i j) (E j i) = B (E i k) (E k i) := by
  have p := h.2 (E j k) (E i j) (E k i)
  simp [GaugeCurvature.comm,unit_mul,hij,hik.symm] at p
  linear_combination p


/-- An arbitrary invariant form has one coupling on a simple factor.
No restriction on its central component is needed. -/
theorem adjoint [Nontrivial I] (h : invariant B) :
    ∃ c : ℂ, ∀ X Y : Mat I, X.trace = 0 → B X Y = c * (X*Y).trace := by
  obtain ⟨o,p,hop⟩ := exists_pair_ne I
  let c := B (E o p) (E p o)
  have same (i j : I) (hij : i ≠ j) : B (E i j) (E j i) = c := by
    by_cases hi : i=o
    · subst i
      exact row h hij hop
    · rw [row h hij hi,h.1]
      exact row h (Ne.symm hi) hop
  refine ⟨c,?_⟩
  intro X Y ht
  let d := B (E o o) Y - c * Y o o
  have col (i j : I) : B.flip Y (E i j) = c * Y j i + if i=j then d else 0 := by
    change B (E i j) Y = _
    by_cases hij : i=j
    · subst j
      rw [ite_eq_left rfl]
      by_cases hi : o=i
      · subst i
        unfold d
        ring
      · have u := h.2 (E i o) (E o i) Y
        rw [extract h hi,same o i hi] at u
        simp [GaugeCurvature.comm,unit_mul,left_entry,right_entry] at u
        unfold d
        linear_combination u
    · rw [ite_eq_right hij,add_zero,extract h hij,same i j hij]
  simpa [ht] using expand (B.flip Y) Y c d col X

/-- The surviving trace contraction really is invariant. -/
theorem trace_invariant (c : ℂ) (X Y Z : Mat I) :
    c * (X*Y).trace = c * (Y*X).trace ∧
      c * (comm X Y * Z).trace + c * (Y * comm X Z).trace = 0 := by
  constructor
  · rw [trace_mul_comm]
  · simp only [GaugeCurvature.comm,sub_mul,mul_sub,trace_sub,mul_assoc]
    rw [trace_mul_comm X (Y * Z),mul_assoc]
    ring

end
end Theory.InternalContractions
