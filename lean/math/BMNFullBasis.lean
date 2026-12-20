import math.BMNUnitaryChain

/-!
# Completeness of the cosine basis on the entire cyclic pair space
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Comparison Matrix Finset
variable {J : ℕ}

abbrev Index (J : ℕ) := Gap (J/2)
abbrev Coefficients (J : ℕ) := Index J → ℝ

theorem within (i : Index J) : 2*i.val ≤ J := by
  have h := i.isLt
  omega

def assemble (J : ℕ) : Coefficients J →ₗ[ℝ] Line J where
  toFun x := ∑ i : Index J, x i • mode J i.val
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul]

theorem assembled (J : ℕ) (x : Coefficients J) :
    assemble J x = ∑ i : Index J, x i • mode J i.val := rfl

theorem even_assemble (J : ℕ) (x : Coefficients J) : EvenLine (assemble J x) := by
  rw [assembled]
  generalize (univ : Finset (Index J)) = s
  induction s using Finset.induction_on with
  | empty => simp [EvenLine,read]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact ((mode_even J _).smul _).add ih

def project (J : ℕ) (u : Line J) : Coefficients J :=
  fun i => mode J i.val ⬝ᵥ u

theorem recover (hJ : 2 ≤ J) (x : Coefficients J) :
    project J (assemble J x) = x := by
  funext i
  simp only [project,assembled,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  have a (j : Index J) : mode J i.val ⬝ᵥ mode J j.val =
      if i = j then 1 else 0 := by
    simp only [orthonormal hJ (within i) (within j),Fin.ext_iff]
  simp [a]

def front (J : ℕ) : Line J →ₗ[ℝ] Coefficients J where
  toFun u := fun i => u ⟨i.val,by have := within i; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem front_injective {u v : Line J} (hu : EvenLine u) (hv : EvenLine v)
    (h : front J u = front J v) : u = v := by
  have e (p : ℕ) (hp : p ≤ J/2) : read u p = read v p := by
    rw [read_at _ (show p ≤ J by omega),read_at _ (show p ≤ J by omega)]
    exact congrFun h ⟨p,by omega⟩
  funext i
  rw [← read_val u i,← read_val v i]
  by_cases hi : i.val ≤ J/2
  · exact e _ hi
  rw [← hu i.val (by omega),← hv i.val (by omega)]
  exact e _ (by omega)

theorem complete (hJ : 2 ≤ J) {u : Line J} (hu : EvenLine u) :
    assemble J (project J u) = u := by
  let A := (front J).comp (assemble J)
  have t : Function.Injective A := by
    intro x y h
    have e := front_injective (even_assemble J x) (even_assemble J y) h
    rw [← recover hJ x,← recover hJ y,e]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp t) (front J u)
  have e := front_injective (even_assemble J x) hu hx
  rw [← e,recover hJ]

theorem project_injective (hJ : 2 ≤ J) {u v : Line J} (hu : EvenLine u) (hv : EvenLine v)
    (h : project J u = project J v) : u = v := by
  rw [← complete hJ hu,h,complete hJ hv]

theorem parseval (hJ : 2 ≤ J) {u : Line J} (hu : EvenLine u) :
    u ⬝ᵥ u = ∑ i : Index J, project J u i ^ 2 := by
  calc
    _ = assemble J (project J u) ⬝ᵥ u := by rw [complete hJ hu]
    _ = _ := by simp only [assembled,sum_dotProduct,smul_dotProduct,smul_eq_mul,project,sq]

end
end Theory.PlaneWave.FullTrace
