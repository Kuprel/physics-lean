import math.CyclicIsometry

/-!
# Recovering a unitary dictionary from scalar vacuum responses

A word acts from right to left. Adjoint labels allow the Gram matrix of
all excited vectors to be read off from vacuum responses alone. Totality
on both sides extends the identification to a unique unitary. Testing
against the total family proves intertwining on every input, without a
separate norm bound on each operator.
-/
namespace Theory.CyclicDictionary
noncomputable section
open CyclicIsometry
open scoped InnerProductSpace

variable {H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {Ω : H} {ω : K} {A : I → H → H} {B : I → K → K} {j : I → I}

def word (A : I → H → H) (Ω : H) : List I → H
  | [] => Ω
  | i :: w => A i (word A Ω w)

def response (A : I → H → H) (Ω : H) (w : List I) := ⟪Ω,word A Ω w⟫_ℂ

def Paired (A : I → H → H) (j : I → I) :=
  ∀ i x y, ⟪A i x,y⟫_ℂ = ⟪x,A (j i) y⟫_ℂ

def Dictionary (A : I → H → H) (B : I → K → K) (Ω : H) (ω : K) (U : H ≃ₗᵢ[ℂ] K) :=
  U Ω = ω ∧ ∀ i x, U (A i x) = B i (U x)

theorem gram (h : Paired A j) (v w : List I) :
    ⟪word A Ω v,word A Ω w⟫_ℂ = response A Ω (v.reverse.map j ++ w) := by
  induction v generalizing w with
  | nil => simp [word,response]
  | cons i v ih =>
    rw [word,h i]
    simpa only [word,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append] using ih (j i :: w)

theorem Paired.right (h : Paired A j) (i : I) (x y : H) :
    ⟪y,A i x⟫_ℂ = ⟪A (j i) y,x⟫_ℂ := by
  rw [← inner_conj_symm, h i,inner_conj_symm]

variable {U : H ≃ₗᵢ[ℂ] K}

theorem Dictionary.words (h : Dictionary A B Ω ω U) (w : List I) :
    U (word A Ω w) = word B ω w := by
  induction w with
  | nil => exact h.1
  | cons i w ih => rw [word,h.2,ih,word]

theorem Dictionary.responses (h : Dictionary A B Ω ω U) :
    ∀ w, response A Ω w = response B ω w := by
  intro w
  rw [response,response,← U.inner_map_map Ω (word A Ω w),h.1,h.words]

variable [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace K] in
theorem unique (ta : Total (word A Ω)) {S : H ≃ₗᵢ[ℂ] K}
    (h : Dictionary A B Ω ω U) (k : Dictionary A B Ω ω S) : U = S := by
  ext x
  exact determine ta (A := U.toLinearIsometry) (B := S.toLinearIsometry)
    (fun i => (h.words i).trans (k.words i).symm) x

theorem of_responses (ta : Total (word A Ω)) (tb : Total (word B ω))
    (ha : Paired A j) (hb : Paired B j)
    (h : ∀ w, response A Ω w = response B ω w) :
    ∃! U : H ≃ₗᵢ[ℂ] K, Dictionary A B Ω ω U := by
  obtain ⟨L,e⟩ := extension (word A Ω) (word B ω) ta
    (fun v w => by rw [gram ha,gram hb,h])
  have onto : Function.Surjective L := by
    suffices LinearMap.range L.toLinearMap = ⊤ from LinearMap.range_eq_top.mp this
    exact full tb L.isometry.isClosedEmbedding.isClosed_range (fun w => ⟨_,e w⟩)
  let U := LinearIsometryEquiv.ofSurjective L onto
  have he (w) : U (word A Ω w) = word B ω w := e w
  have lift (i : I) (x : H) : U (A i x) = B i (U x) := by
    apply sub_eq_zero.mp
    apply tb
    intro w
    rw [inner_sub_right,hb.right i,← he w,U.inner_map_map,ha.right i,he w]
    change ⟪word A Ω (j i :: w),x⟫_ℂ - ⟪word B ω (j i :: w),U x⟫_ℂ = 0
    rw [← he,U.inner_map_map,sub_self]
  have d : Dictionary A B Ω ω U := ⟨he [],lift⟩
  exact ⟨U,d,fun _ hu => unique ta hu d⟩

theorem criterion (ta : Total (word A Ω)) (tb : Total (word B ω))
    (ha : Paired A j) (hb : Paired B j) :
    (∃ U : H ≃ₗᵢ[ℂ] K, Dictionary A B Ω ω U) ↔
    ∀ w, response A Ω w = response B ω w :=
  ⟨fun ⟨_,h⟩ => h.responses,fun h => (of_responses ta tb ha hb h).exists⟩

end
end Theory.CyclicDictionary
