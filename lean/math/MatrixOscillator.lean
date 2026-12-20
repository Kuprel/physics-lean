import math.CompletedFock

/-!
# Matrix oscillator and infinitesimal conjugation

The matrix oscillator has one complex coordinate per entry. Its invariant
Laplacian contracts opposite indices. We work on polynomials throughout.
Restriction to a diagonal matrix turns the off-diagonal second derivatives
into divided differences. The identity is polynomial even at collisions.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial QuantumField

abbrev Poly (ι : Type) := Fock ι
abbrev Entry (n : ℕ) := Fin n × Fin n

variable {ι : Type}

theorem mixed (i j : ι) (f : Poly ι) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) :=
  DFunLike.congr_fun (fockLower_comm i j) f

section Laplacian
variable [Fintype ι]

def lap (e : ι → ι) : Module.End ℂ (Poly ι) :=
  ∑ i, fockLower i * fockLower (e i)

theorem lap_apply (e : ι → ι) (f : Poly ι) :
    lap e f = ∑ i, pderiv i (pderiv (e i) f) := by
  simp only [lap, LinearMap.sum_apply, Module.End.mul_apply, fockLower_apply]

theorem lap_d (e : ι → ι) (i : ι) (f : Poly ι) :
    lap e (pderiv i f) = pderiv i (lap e f) := by
  rw [lap_apply, lap_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mixed (e j) i, mixed j i]

theorem lap_X (e : ι → ι) (he : Function.Involutive e) (i : ι) (f : Poly ι) :
    lap e (X i * f) = 2 * pderiv (e i) f + X i * lap e f := by
  classical
  have d (j : ι) :
      pderiv j (pderiv (e j) (X i * f)) =
      (if i = e j then pderiv j f else 0) + (if i = j then pderiv (e j) f else 0) +
        X i * pderiv j (pderiv (e j) f) := by
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add]
    split_ifs <;> simp [*]
    ring
  have eq (j : ι) : i = e j ↔ e i = j := by rw [← he.injective.eq_iff (a := i), he j]
  simp only [lap_apply, d, eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, two_mul]

end Laplacian

variable {n : ℕ}

/-- The infinitesimal change in direction [Z,Eᵢⱼ]. -/
def generator (i j : Fin n) : Module.End ℂ (Poly (Entry n)) :=
  ∑ k : Fin n, (fockRaise (k,i) * fockLower (k,j) - fockRaise (j,k) * fockLower (i,k))

theorem generate (i j : Fin n) (f : Poly (Entry n)) :
    generator i j f = ∑ k, (X (k,i) * pderiv (k,j) f - X (j,k) * pderiv (i,k) f) := by
  simp only [generator, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply,
    fockRaise_apply, fockLower_apply]

theorem generate_mul (i j : Fin n) (f g : Poly (Entry n)) :
    generator i j (f*g) = generator i j f * g + f * generator i j g := by
  simp only [generate, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem generate_lap (i j : Fin n) (f : Poly (Entry n)) :
    generator i j (lap Prod.swap f) = lap Prod.swap (generator i j f) := by
  have inv : Function.Involutive (Prod.swap : Entry n → Entry n) := fun _ => rfl
  rw [generate, generate, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sub, lap_X _ inv, lap_X _ inv, lap_d, lap_d]
  simp only [Prod.swap_prod_mk, mixed (i,k) (k,j)]
  ring

def Invariant (f : Poly (Entry n)) : Prop := ∀ i j, generator i j f = 0

variable {f g : Poly (Entry n)}

theorem Invariant.mul (hf : Invariant f) (hg : Invariant g) : Invariant (f*g) := by
  intro i j
  rw [generate_mul, hf, hg, zero_mul, mul_zero, add_zero]

theorem Invariant.laplacian (hf : Invariant f) : Invariant (lap Prod.swap f) := by
  intro i j
  rw [generate_lap, hf, map_zero]

/-- Restriction of a polynomial to diagonal matrices. -/
def restrict : Poly (Entry n) →ₐ[ℂ] Poly (Fin n) :=
  aeval (fun a => if a.1 = a.2 then X a.1 else 0)

theorem restrict_X (i j : Fin n) :
    restrict (X (i,j)) = if i = j then X i else 0 := by simp [restrict]

theorem restrict_d (i : Fin n) (f : Poly (Entry n)) :
    restrict (pderiv (i,i) f) = pderiv i (restrict f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [restrict]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f a h =>
    rcases a with ⟨j,k⟩
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, pderiv_mul, h, restrict_X]
    by_cases e : j = k
    · subst k
      by_cases d : j = i <;> simp [pderiv_X, d]
    · simp [e, pderiv_X, show (j,k) ≠ (i,i) by grind]

/-- Only the infinitesimal change with indices i,j is used. -/
theorem divided (hf : Invariant f) (i j : Fin n) :
    (X i - X j) * restrict (pderiv (j,i) (pderiv (i,j) f)) =
      pderiv i (restrict f) - pderiv j (restrict f) := by
  have h := congrArg (fun g : Poly (Entry n) => restrict (pderiv (j,i) g)) (hf i j)
  simp only [generate, map_sum, map_sub, pderiv_mul, map_add, map_mul, restrict_X, pderiv_X,
    Pi.single_apply, Prod.mk.injEq, and_true, true_and, map_zero,
    ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, restrict_d] at h
  linear_combination h

end
end Theory.MatrixOscillator
