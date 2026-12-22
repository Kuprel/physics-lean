import math.SchwingerGrowth
import physics.BulkRotation

/-!
# Joint Schwinger distributions for the interacting plane

Griffiths positivity applies to every entry of the lattice moment tensor,
including repeated sites. This lets a single positive product dominate
a test of all positions together. The Gaussian recursion then bounds the
distribution order and the constants simultaneously in the number of fields.
-/
namespace Theory.SchwingerGrowth
open Filter Topology Finset
open QuarticLattice (Site Space grid spacing)
open BulkDistribution (Plane Test point coord weight wp Φ)
open BulkState (state)
open SmearFourth (Weak E)
open PolynomialGriffiths (Poly)
open PolynomialComparison (X)
open PowerClustering (gauss)
open scoped SchwartzMap
noncomputable section

variable {k n : ℕ} {t : ℝ} (ht : Weak t)

include ht in
theorem positive (j : Fin k → Site n) : 0 ≤ E t (monomial j) := by
  rw [← BulkCorrelations.read ht]
  exact PolynomialComparison.pos _ le_rfl (poly j)

include ht in
theorem factor (n : ℕ) (f : Fin k → Plane → ℝ) :
    sample t n (tensor f) = E t (fun x => ∏ i, X (mesh n (f i)) x) := by
  have a (x : Space n) : (∏ i, X (mesh n (f i)) x) =
      ∑ j : Fin k → Site n, ((spacing n^2)^k * tensor f (point ∘ j)) * monomial j x := by
    unfold X
    rw [prod_univ_sum (fun _ => univ) (fun i j => mesh n (f i) j * x j),
      Fintype.piFinset_univ]
    simp only [mesh,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      tensor,Function.comp_apply,monomial]
  simp_rw [a]
  exact (StableTilt.linear (grid n 1).stable ht.1.le
    (fun j : Fin k → Site n => (spacing n^2)^k * tensor f (point ∘ j))
    (fun j => (poly j).cone.obs)).symm

theorem agrees (n : ℕ) (f : Fin k → Test) :
    sample t n (tensor (fun i => f i)) = BulkRotation.full ht univ f n := by
  rw [factor ht]
  change E t _ = E t ((∏ i, Φ ht (f i)).val n)
  congr 1
  funext x
  rw [BulkRotation.read]
  simp only [SmearedQuartic.value,FreeKernel.eval,mesh,BulkDistribution.coeff,X]

include ht in
theorem mass (n k : ℕ) : sample t n (majorant (k := k)) ≤ gauss 512 k := by
  change sample t n (tensor (fun _ : Fin k => w)) ≤ _
  rw [factor ht]
  simp only [prod_const,card_univ,Fintype.card_fin]
  exact (BulkCorrelations.powers ht (integrable_weight n) k).trans_eq (by norm_num)
include ht in
theorem domination {F : Points k → ℝ} {C : ℝ} (p : 0 ≤ C)
    (h : ∀ x, |F x| ≤ C * majorant x) (n : ℕ) :
    |sample t n F| ≤ C * gauss 512 k := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass ht n k) p)
  unfold sample
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have a := positive ht j
  have b : 0 ≤ (spacing n ^ 2)^k := by positivity
  rw [abs_mul,abs_mul,abs_of_nonneg b,abs_of_nonneg a,← mul_assoc,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _) b) a

include ht in
theorem uniform (F : Joint k) (n : ℕ) :
    |sample t n F| ≤ Real.exp 8192 * (k.factorial:ℝ)^2 * seminorm F := by
  have p : 0 ≤ seminorm F := apply_nonneg _ _
  have a := domination ht (by positivity : 0 ≤ 2^(4*k)*seminorm F) (decay F) n
  rw [mul_right_comm] at a
  exact a.trans (mul_le_mul_of_nonneg_right (growth k) p)

end
end Theory.SchwingerGrowth
