import math.SchwingerBlocks
import math.JointMesh

/-!
# The connected four-point function cannot be a contact term

The tree estimate and a uniform fourth-power row sum bound the
pointwise connected density, including for repeated arguments.
Consequently its continuum action on a joint compact test is
controlled by the integral of the absolute value of the test.
-/
namespace Theory.SchwingerDefect
open Filter Topology Finset MeasureTheory
open QuarticLattice (Site spacing)
open BulkDistribution (Plane Test point)

open SchwingerGrowth (Points Joint tensor sample monomial mesh seminorm)
open SchwingerBlocks (W ρ δ)
open SchwingerApprox (Sums Local)
open SmearFourth (E)
open PositiveSmear (D w wp)

noncomputable section
variable {n : ℕ} {t : ℝ}

def density (t : ℝ) (i j k l : Site n) := LatticeSkeleton.deficit 1 t (w n) wp i j k l

theorem four (x y z u : ℝ) : x*y*z*u ≤ x^4+y^4+z^4+u^4 := by
  linarith only [sq_nonneg (x*y-z*u),sq_nonneg (x^2-y^2),sq_nonneg (z^2-u^2),
    sq_nonneg (x^2),sq_nonneg (y^2),sq_nonneg (z^2),sq_nonneg (u^2)]

/-- Minus the fourth cumulant tested on all four arguments together. -/
def deficit (t : ℝ) (n : ℕ) (F : Points 4 → ℝ) :=
  ∑ j : Fin 4 → Site n, ((spacing n^2)^4 * F (point ∘ j)) *
    density t (j 0) (j 1) (j 2) (j 3)

abbrev Perm := Equiv.Perm (Fin 4)
def cycle : Perm := ⟨![0,2,3,1],![0,3,1,2],by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

def block {α : Type} (σ : Perm) :
    (Fin 4 → α) ≃ (Fin 2 → α) × (Fin 2 → α) where
  toFun j := (![j (σ 0),j (σ 1)],![j (σ 2),j (σ 3)])
  invFun p := ![p.1 0,p.1 1,p.2 0,p.2 1] ∘ σ.symm
  left_inv j := by
    funext i
    obtain ⟨l,rfl⟩ := σ.surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    fin_cases l <;> rfl
  right_inv p := by
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    ext i <;> fin_cases i <;> rfl

theorem cartesian {α : Type} [Fintype α] (u v : α → ℝ) :
    (∑ i, u i) * (∑ i, v i) = ∑ z : α × α, u z.1 * v z.2 := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]

theorem contraction (t : ℝ) (n : ℕ) (f : Fin 4 → Plane → ℝ) (σ : Perm) :
    (∑ j : Fin 4 → Site n, ((spacing n^2)^4 * tensor f (point ∘ j)) *
      (D t (j (σ 0)) (j (σ 1)) * D t (j (σ 2)) (j (σ 3)))) =
    sample t n (tensor ![f (σ 0),f (σ 1)]) * sample t n (tensor ![f (σ 2),f (σ 3)]) := by
  rw [SchwingerGrowth.sample,SchwingerGrowth.sample,cartesian]
  apply Fintype.sum_equiv (block σ)
  intro j
  have r (i : Fin 2 → Site n) : E t (monomial i) = D t (i 0) (i 1) := by
    have e : monomial i = fun x => x (i 0)*x (i 1) := by
      funext x
      exact Fin.prod_univ_two (fun l => x (i l))
    rw [e]
    rfl
  have e : tensor f (point ∘ j) = ∏ i, f (σ i) (point (j (σ i))) :=
    (Equiv.prod_comp σ (fun i => f i (point (j i)))).symm
  rw [e,Fin.prod_univ_four]
  simp only [r,tensor,Fin.prod_univ_two,Function.comp_apply,block,Equiv.coe_fn_mk,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

def covariance (t : ℝ) (f g : Test) (n : ℕ) := sample t n (tensor ![⇑f,⇑g])

def crossed (t : ℝ) (f : Fin 4 → Test) (σ : Perm) (n : ℕ) :=
  covariance t (f (σ 0)) (f (σ 1)) n * covariance t (f (σ 2)) (f (σ 3)) n

theorem expansion (t : ℝ) (n : ℕ) (f : Fin 4 → Test) :
    deficit t n (tensor (fun i => f i)) =
      crossed t f 1 n + crossed t f cycle n + crossed t f cycle.symm n -
        sample t n (tensor (fun i => f i)) := by
  let g := fun i => ⇑(f i)
  have r (σ : Perm) := (contraction t n g σ).symm
  have four (j : Fin 4 → Site n) :
      E t (monomial j) = LatticeSkeleton.four 1 t (w n) wp (j 0) (j 1) (j 2) (j 3) := by
    apply congrArg (E t) (a₂ := fun x => x (j 0)*x (j 1)*(x (j 2)*x (j 3)))
    funext x
    simp only [monomial,Fin.prod_univ_four,mul_assoc]
  unfold crossed covariance
  rw [r,r,r,SchwingerGrowth.sample,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [four,density,LatticeSkeleton.deficit]
  simp only [mul_sub,mul_add]
  rfl

def action (t : ℝ) (F : Points 4 → ℝ) := limUnder atTop (fun n => deficit t n F)

end
end Theory.SchwingerDefect
