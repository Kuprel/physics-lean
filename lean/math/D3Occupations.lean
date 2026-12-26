import math.D3Hilbert

/-!
# From unordered wave functions to occupation numbers

An enumeration of the admissible charges provides a unitary to an
occupation space. Surjectivity uses the fact that the brane count
is recovered as the sum of the occupations. No upper bound on that
sum is required.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open DiagonalEnergy OccupationEmbedding
open scoped Classical
variable {N : ℕ} {P : Slot N → Prop} {I : Type} [Fintype I]

def indexDegree (a : Index P) := degree a.2.val
def evolution (P : Slot N → Prop) := BosonLevels.flow (indexDegree (P := P))

theorem motion (v : States P) (t : ℝ) (m : ℕ) (x : Config m) :
    wave ((evolution P).U t v) m x = wave v m (QuantumField.phase (-t) • x) := by
  rw [wave,wave,realize,realize,rotation]
  apply congrArg (fun b => symmetrize b x)
  funext p
  by_cases h : Meets P p
  · rw [row,row,dite_eq_left h,dite_eq_left h]
    rfl
  rw [row,row,dite_eq_right h,dite_eq_right h,mul_zero]

theorem index_ext (a b : Index P) (h : ∀ j, a.2.val j = b.2.val j) : a = b := by
  rcases a with ⟨m,p,hp⟩
  rcases b with ⟨n,q,hq⟩
  have d : m = n := (Pattern.total p).symm.trans
    ((Finset.sum_congr rfl fun j _ => h j).trans (Pattern.total q))
  subst n
  exact congrArg (Sigma.mk m) (Subtype.ext (Pattern.ext h))

variable (e : I ↪ Slot N) (h : Set.range e = {j | P j})

def occupations (a : Index P) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a.2.val (e i))

theorem outside (a : Index P) {j : Slot N} (d : ¬ P j) : a.2.val j = 0 :=
  Nat.eq_zero_of_not_pos fun u => d (a.2.property j u)

include h

theorem occupations_bijective : Function.Bijective (occupations (P := P) e) := by
  constructor
  · intro a b k
    apply index_ext
    intro j
    by_cases p : P j
    · obtain ⟨i,rfl⟩ := (show j ∈ Set.range e by rwa [h])
      exact congrArg (fun c : I →₀ ℕ => c i) k
    rw [outside a p,outside b p]
  intro c
  let f := Function.extend e (fun i => c i) (fun _ => 0)
  let p : Profile N (∑ j, f j) := ⟨f,rfl⟩
  have u : Meets P p := by
    intro j l
    by_contra d
    have g : j ∉ Set.range e := by rwa [h]
    change 0 < f j at l
    rw [show f j = 0 from Function.extend_apply' _ _ _ g] at l
    exact lt_irrefl _ l
  refine ⟨⟨_,p,u⟩,?_⟩
  ext i
  change f (e i) = c i
  exact e.injective.extend_apply (fun j => c j) (fun _ => 0) i

theorem degree_eq (a : Index P) :
    Finsupp.weight (fun i => (e i).val) (occupations e a) = indexDegree a := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  unfold indexDegree degree
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro j hj
    rw [h] at hj
    rw [outside _ hj,zero_mul]
  intro i
  rw [nsmul_eq_mul,Nat.cast_id]
  rfl

def occupationUnitary (h : Set.range e = {j | P j}) : States P ≃ₗᵢ[ℂ] Space (I →₀ ℕ) :=
  let f := (Equiv.ofBijective _ (occupations_bijective e h)).toEmbedding
  LinearIsometryEquiv.ofSurjective (embed f) (fun x =>
    (OccupationEmbedding.range f x).mpr fun j _ => (occupations_bijective e h).2 j)

theorem occupation_value (x : States P) (a : Index P) :
    occupationUnitary e h x (occupations e a) = x a :=
  hit (Equiv.ofBijective _ (occupations_bijective e h)).toEmbedding x a

theorem occupation_time (t : ℝ) (x : States P) :
    occupationUnitary e h ((evolution P).U t x) =
      (BosonLevels.flow (fun c => Finsupp.weight (fun i => (e i).val) c)).U t
        (occupationUnitary e h x) := by
  apply lp.ext
  funext c
  obtain ⟨a,rfl⟩ := (occupations_bijective e h).2 c
  rw [occupation_value]
  change QuantumField.phase (t * -(indexDegree a:ℝ)) * x a =
    QuantumField.phase (t * -(Finsupp.weight (fun i => (e i).val) (occupations e a):ℝ)) *
      occupationUnitary e h x (occupations e a)
  rw [degree_eq e h,occupation_value]

end
end Theory.Giant
