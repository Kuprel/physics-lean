import math.EventBorn
import math.EventJoint

/-!
# Which signed comparisons can finite Gaussian families realize?

The exact criterion for the normalized contrast is finite rank,
symmetry and zero diagonal. The construction gives normalized states
in a Schrödinger space with at most one displacement component per
independent column. It makes no assertion about prescribed raw entries.
-/

namespace Theory.EventGeometry
noncomputable section
open Set Module
open scoped Real

variable {E : Type*} {ι : Type*} [Fintype ι] {D : Table E}

def column (D : Table E) (y : E) := fun x => D x y

def profiles (D : Table E) := Submodule.span ℝ (range (column D))

theorem column_mem (D : Table E) (y : E) : column D y ∈ profiles D :=
  Submodule.subset_span (mem_range_self _)

def FiniteRank (D : Table E) := FiniteDimensional ℝ (profiles D)

def rank (D : Table E) := finrank ℝ (profiles D)

def product (A B : E → ι → ℝ) : Table E := fun x y => ∑ i, A x i * B y i

theorem finite_product (A B : E → ι → ℝ) : FiniteRank (product A B) := by
  let F : ι → E → ℝ := fun i x => A x i
  let K := Submodule.span ℝ (range F)
  have _ : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_range F)
  have e : profiles (product A B) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have eq : column (product A B) y = ∑ i, B y i • F i := by
      funext x
      simp [column,product,Finset.sum_apply,F,mul_comm]
    rw [eq]
    exact K.sum_mem fun i _ => K.smul_mem _ (Submodule.subset_span (mem_range_self i))
  exact Module.Finite.of_injective (Submodule.inclusion e) (Submodule.inclusion_injective e)

theorem FiniteRank.factor (h : FiniteRank D) :
    ∃ A B : E → Fin (rank D) → ℝ, D = product A B := by
  let _ : FiniteDimensional ℝ (profiles D) := h
  let b := finBasis ℝ (profiles D)
  let Y (y : E) : profiles D := ⟨column D y,column_mem D y⟩
  refine ⟨fun x i => (b i).val x,fun y i => b.repr (Y y) i,?_⟩
  funext x y
  have e := congrArg (fun f : profiles D => f.val x) (b.sum_repr (Y y))
  simpa only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul,
    mul_comm] using! e.symm

theorem FiniteRank.add {K : Table E} (a : FiniteRank D) (b : FiniteRank K) :
    FiniteRank (D + K) := by
  obtain ⟨u,v,eu⟩ := a.factor
  obtain ⟨x,y,ex⟩ := b.factor
  rw [eu,ex]
  have h := finite_product (fun p => Sum.elim (u p) (x p)) (fun p => Sum.elim (v p) (y p))
  convert! h using 1
  funext p q
  simp [product,Fintype.sum_sum_type]

namespace Gaussian

theorem finite (A B : E → ι → ℝ) : FiniteRank (contrast (table A B)) := by
  have h : contrast (table A B) =
      product (fun x => Sum.elim (A x) (B x)) (fun y => Sum.elim (-B y) (-A y)) +
      product (fun x => ![product A B x x,1]) (fun y => ![1,product A B y y]) := by
    funext x y
    simp only [difference,Pi.add_apply,product,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Pi.neg_apply,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_one,one_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact (finite_product _ _).add (finite_product _ _)

theorem realize (b : Balanced D) (h : FiniteRank D) :
    ∃ A B : E → Fin (rank D) → ℝ, contrast (table A B) = D := by
  obtain ⟨A,B,e⟩ := h.factor
  refine ⟨A,fun y i => -B y i / 2,?_⟩
  funext x y
  calc
    _ = (product A B x y + product A B y x - product A B x x - product A B y y)/2 := by
      rw [difference]
      simp only [product,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = D x y := by rw [← e,b.symm y x,b.zero,b.zero]; ring

theorem criterion (D : Table E) :
    (∃ (m : ℕ) (A B : E → Fin m → ℝ), contrast (table A B) = D) ↔
    Balanced D ∧ FiniteRank D := by
  constructor
  · rintro ⟨_,A,B,rfl⟩
    exact ⟨balanced _,finite A B⟩
  · rintro ⟨b,h⟩
    exact ⟨_,realize b h⟩

theorem realization (b : Balanced D) (h : FiniteRank D) :
    ∃ P : Table E, Born P ∧ Valid P ∧ contrast P = D := by
  obtain ⟨A,B,e⟩ := realize b h
  exact ⟨_,born A B,valid A B,e⟩

end Gaussian
end
end Theory.EventGeometry
