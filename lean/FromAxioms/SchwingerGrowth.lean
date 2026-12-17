import FromAxioms.BulkRotation

/-!
# Joint Schwinger distributions for the interacting plane

Griffiths positivity applies to every entry of the lattice moment tensor,
including repeated sites. This lets a single positive product dominate
a test of all positions together. The Gaussian recursion then bounds the
distribution order and the constants simultaneously in the number of fields.
-/
namespace FromAxioms.SchwingerGrowth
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

abbrev Points (k : ℕ) := Fin k → Plane
abbrev Joint (k : ℕ) := 𝓢(Points k, ℝ)

def tensor (f : Fin k → Plane → ℝ) (x : Points k) := ∏ i, f i (x i)

def monomial (j : Fin k → Site n) (x : Space n) := ∏ i, x (j i)

theorem poly (j : Fin k → Site n) : Poly 1 (monomial j) := by
  suffices ∀ s : Finset (Fin k), Poly 1 (fun x : Space n => ∏ i ∈ s, x (j i)) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact PolynomialGriffiths.Poly.const 1 zero_le_one
  | @insert i s h ih => simp only [prod_insert h]; exact (PolynomialGriffiths.Poly.coord 1 (j i)).mul ih

include ht in
theorem positive (j : Fin k → Site n) : 0 ≤ E t (monomial j) := by
  rw [← BulkCorrelations.read ht]
  exact PolynomialComparison.pos _ le_rfl (poly j)

def sample (t : ℝ) (n : ℕ) (F : Points k → ℝ) :=
  ∑ j : Fin k → Site n, ((spacing n ^ 2)^k * F (point ∘ j)) * E t (monomial j)

def mesh (n : ℕ) (f : Plane → ℝ) (i : Site n) := spacing n^2 * f (point i)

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

def w (z : Plane) := weight z.1 * weight z.2
def majorant (x : Points k) := ∏ i, w (x i)

theorem w_pos (z : Plane) : 0 < w z := mul_pos (wp _) (wp _)

theorem w_le (z : Plane) : w z ≤ 1 := by
  have h (r : ℝ) : weight r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  exact mul_le_one₀ (h _) (wp _).le (h _)

theorem integrable_weight (n : ℕ) : BulkCorrelations.Sample 16 (mesh n w) := by
  refine ⟨fun i => mul_nonneg (sq_nonneg _) (w_pos _).le,fun i => ?_,?_⟩
  · rw [mesh,mul_comm]
    exact mul_le_mul_of_nonneg_right ((w_le _).trans (by norm_num)) (sq_nonneg _)
  let g (i : QuarticLattice.Axis n) := spacing n * weight (coord i)
  have h (i j : QuarticLattice.Axis n) : mesh n w (i,j) = g i * g j := by
    simp only [mesh,w,point,g]; ring
  rw [Fintype.sum_prod_type]
  simp only [h,← mul_sum,← sum_mul]
  have p : 0 ≤ ∑ i, g i := sum_nonneg fun _ _ =>
    mul_nonneg (MassiveGreen.spacing_pos n).le (wp _).le
  exact (mul_self_le_mul_self p (BulkDistribution.total n)).trans (by norm_num)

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

def seminorm (F : Joint k) :=
  (Finset.Iic (4*k,0)).sup (schwartzSeminormFamily ℝ (Points k) ℝ) F

theorem majorant_pos (x : Points k) : 0 < majorant x :=
  prod_pos fun _ _ => w_pos _

theorem comparison (x : Points k) : 1 ≤ (1 + ‖x‖)^(4*k) * majorant x := by
  have a (i : Fin k) : 1 ≤ (1 + ‖x‖)^4 * w (x i) := by
    have b := norm_le_pi_norm x i
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at b
    rw [w,weight,weight,← mul_inv,← div_eq_mul_inv,one_le_div (by positivity),
      show (4:ℕ) = 2+2 by decide,pow_add]
    gcongr
    · exact b.1
    · exact b.2
  simpa only [majorant,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul] using
    (Finset.one_le_prod (s := univ) (fun i _ => a i))

theorem decay (F : Joint k) (x : Points k) :
    |F x| ≤ (2^(4*k)*seminorm F) * majorant x := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (4*k,0)) (k := 4*k) (n := 0) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,mul_comm] at h
  refine (le_mul_of_one_le_right (abs_nonneg _) (comparison x)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (majorant_pos _).le

theorem factorial (k : ℕ) : gauss 512 k ≤ 512^k * k.factorial := by
  induction k using Nat.twoStepInduction with
  | zero => simp [gauss]
  | one => simp [gauss]
  | more k ih _ =>
    rw [gauss,Nat.factorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
    push_cast
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (k:ℝ)+1 by positivity)) (by norm_num : (0:ℝ) ≤ 512)).trans ?_
    calc
      _ ≤ ((k:ℝ)+1) * (512^k * k.factorial) * 512 * (512*(k+1+1)) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring

theorem growth (k : ℕ) :
    2^(4*k) * gauss 512 k ≤ Real.exp 8192 * (k.factorial : ℝ)^2 := by
  have a := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp 8192 (by norm_num : (0:ℝ) ≤ 8192) k)
  refine (mul_le_mul_of_nonneg_left (factorial k) (by positivity : 0 ≤ (2:ℝ)^(4*k))).trans ?_
  rw [pow_mul,← mul_assoc,← mul_pow,show (2:ℝ)^4*512 = 8192 by norm_num,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right a (by positivity)

include ht in
theorem uniform (F : Joint k) (n : ℕ) :
    |sample t n F| ≤ Real.exp 8192 * (k.factorial:ℝ)^2 * seminorm F := by
  have p : 0 ≤ seminorm F := apply_nonneg _ _
  have a := domination ht (by positivity : 0 ≤ 2^(4*k)*seminorm F) (decay F) n
  rw [mul_right_comm] at a
  exact a.trans (mul_le_mul_of_nonneg_right (growth k) p)

end
end FromAxioms.SchwingerGrowth
