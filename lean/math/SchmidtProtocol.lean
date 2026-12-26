import Mathlib
import math.Irreducible

/-!
# Pure-state LOCC in Schmidt coordinates

A node is a measurement by either party in the current Schmidt bases,
followed by a message giving its outcome. The unnormalized reduced matrix
on the untouched side is D A† A D (up to transpose), with D = diag √p.
Its eigenvalues are exactly the squared Schmidt coefficients of the branch,
times its probability. Local basis changes are free. A protocol is a finite tree and every branch must give the target,
with no postselection. Added systems, discarded parts and mixed states, which `Locc.LabReachable` allows, are left out. `SchmidtLocc.nielsen_locc` proves the same condition with them.

We use the doubly stochastic characterization of majorization. The forward
proof retains every possible measurement basis. The reverse proof constructs
a diagonal Kraus measurement, including on the zero-probability input space.
-/
namespace Theory.SchmidtProtocol
open Matrix Real
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D]
abbrev Op (D : Type) := Matrix D D ℂ
def ket (p : D → ℝ) : Op D := diagonal fun i => (√(p i) : ℂ)
def diagC (p : D → ℝ) : Op D := diagonal fun i => (p i : ℂ)
def Prob (p : D → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def Majorized (p q : D → ℝ) :=
  ∃ M : Matrix D D ℝ, M ∈ doublyStochastic ℝ D ∧ M *ᵥ q = p

inductive Protocol (q : D → ℝ) : (D → ℝ) → Prop
  | done : Protocol q q
  | measure {p : D → ℝ} {J : Type} [Fintype J]
      (w : J → ℝ) (r : J → D → ℝ) (A V : J → Op D)
      (hp : Prob p) (hw : Prob w) (hr : ∀ j, Prob (r j))
      (tp : ∑ j, (A j)ᴴ * A j = 1)
      (basis : ∀ j, V j ∈ unitaryGroup D ℂ)
      (branch : ∀ j, ket p * ((A j)ᴴ * A j) * ket p =
        V j * diagC (w j • r j) * (V j)ᴴ)
      (next : ∀ j, Protocol q (r j)) : Protocol q p

def transition (V : Op D) : Matrix D D ℝ := Matrix.of fun i j => ‖V i j‖^2

theorem stochastic {V : Op D} (hv : V ∈ unitaryGroup D ℂ) :
    transition V ∈ doublyStochastic ℝ D := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => sq_nonneg _, fun i => ?_,fun i => ?_⟩
  · have h : V * Vᴴ = 1 := hv.2
    have e := congrArg (fun M : Op D => M i i) h
    apply Complex.ofReal_injective
    simpa [transition,Matrix.mul_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq] using e
  · have h : Vᴴ * V = 1 := hv.1
    have e := congrArg (fun M : Op D => M i i) h
    apply Complex.ofReal_injective
    have hc (x : ℂ) : starRingEnd ℂ x * x = (‖x‖:ℂ)^2 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    simpa [transition,Matrix.mul_apply,hc] using e

theorem diagonal_entry (V : Op D) (p : D → ℝ) (i : D) :
    (V * diagC p * Vᴴ) i i = ((transition V *ᵥ p) i : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [diagC,Matrix.mul_diagonal,conjTranspose_apply,mulVec,dotProduct,
    transition,of_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_right_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem square {p : D → ℝ} (hp : Prob p) : ket p * ket p = diagC p := by
  rw [ket,diagonal_mul_diagonal,diagC,diagonal_eq_diagonal_iff]
  intro i
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hp.1 i)]

theorem necessary {p q : D → ℝ} (h : Protocol q p) : Majorized p q := by
  induction h with
  | done => exact ⟨1,(doublyStochastic ℝ D).one_mem,one_mulVec _⟩
  | @measure p J inst w r A V hp hw hr tp basis branch _ ih =>
    choose M hm he using ih
    refine ⟨∑ j, w j • (transition (V j) * M j),?_,?_⟩
    · exact convex_doublyStochastic.sum_mem (fun j _ => hw.1 j) hw.2
        (fun j _ => (doublyStochastic ℝ D).mul_mem (stochastic (basis j)) (hm j))
    · have e : ∑ j, V j * diagC (w j • r j) * (V j)ᴴ = diagC p := by
        simp_rw [← branch]
        rw [← Matrix.sum_mul,← Matrix.mul_sum,tp,Matrix.mul_one,square hp]
      funext i
      apply Complex.ofReal_injective
      have hi := congrArg (fun X : Op D => X i i) e
      simp only [Matrix.sum_apply,diagonal_entry,mulVec_smul,Pi.smul_apply,smul_eq_mul] at hi
      rw [sum_mulVec]
      simpa only [smul_mulVec,← mulVec_mulVec,he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Complex.ofReal_sum,diagC,diagonal_apply_eq] using hi

def relabel (σ : Equiv.Perm D) : Op D :=
  (1 : Op D).submatrix σ (Equiv.refl D)

theorem relabel_basis (σ : Equiv.Perm D) : relabel σ ∈ unitaryGroup D ℂ := by
  rw [mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,relabel,
    conjTranspose_submatrix,conjTranspose_one,one_submatrix_mul]
  ext i j
  simp [Matrix.one_apply]

theorem relabel_diag (σ : Equiv.Perm D) (p : D → ℝ) :
    relabel σ * diagC p * (relabel σ)ᴴ = diagC (p ∘ σ) := by
  rw [relabel,conjTranspose_submatrix,conjTranspose_one,one_submatrix_mul,mul_submatrix_one]
  ext i j
  simp [diagC,diagonal_apply]

/-- Realize any convex combination of relabelled target spectra.
In particular two labels suffice for a two-coordinate mixing step. -/
theorem permutations {p q : D → ℝ} (hp : Prob p) (hq : Prob q)
    {J : Type} [Fintype J] (w : J → ℝ) (hw : Prob w) (σ : J → Equiv.Perm D)
    (he : ∀ i, ∑ j, w j * q (σ j i) = p i) : Protocol q p := by
  let a := fun j i => if p i = 0 then w j else w j * q (σ j i) / p i
  have ha (j i) : 0 ≤ a j i := by
    unfold a
    split
    · exact hw.1 _
    · exact div_nonneg (mul_nonneg (hw.1 _) (hq.1 _)) (hp.1 _)
  have sum (i) : ∑ j, a j i = 1 := by
    by_cases h : p i = 0
    · simpa [a,h] using hw.2
    · simp only [a,ite_eq_right h,← Finset.sum_div,he,div_self h]
  have mul (j i) : p i * a j i = w j * q (σ j i) := by
    by_cases h : p i = 0
    · have ht := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun t _ => mul_nonneg (hw.1 t) (hq.1 (σ t i)))).mp ((he i).trans h) j (Finset.mem_univ _)
      rw [h,zero_mul,ht]
    · rw [show a j i = _ from ite_eq_right h,mul_div_cancel₀ _ h]
  have effect (j) : (ket (a j))ᴴ * ket (a j) = diagC (a j) := by
    rw [ket,diagonal_conjTranspose,diagonal_mul_diagonal,diagC,diagonal_eq_diagonal_iff]
    intro i
    simp only [Pi.star_apply,Complex.conj_ofReal,Complex.star_def,← Complex.ofReal_mul,
      Real.mul_self_sqrt (ha j i)]
  refine Protocol.measure w (fun _ => q) (fun j => ket (a j)) (fun j => relabel (σ j))
    hp hw (fun _ => hq) ?_ (fun _ => relabel_basis _) ?_ (fun _ => Protocol.done)
  · ext i k
    by_cases h : i = k <;>
      simp [effect,Matrix.sum_apply,diagC,Matrix.one_apply,h,← Complex.ofReal_sum,sum]
  · intro j
    rw [effect,relabel_diag,ket,diagC,diagC,diagonal_mul_diagonal,diagonal_mul_diagonal,
      diagonal_eq_diagonal_iff]
    intro i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,← Complex.ofReal_mul]
    rw [mul_right_comm,Real.mul_self_sqrt (hp.1 i),mul]

theorem nielsen {p q : D → ℝ} (hp : Prob p) (hq : Prob q) :
    Protocol q p ↔ Majorized p q := by
  refine ⟨necessary,?_⟩
  rintro ⟨M,hm,e⟩
  obtain ⟨w,hw,sw,rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  apply permutations hp hq w ⟨hw,sw⟩ id
  intro i
  simpa only [sum_mulVec,smul_mulVec,permMatrix_mulVec,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Function.comp_apply,id] using congrFun e i

theorem two_level {p q : D → ℝ} (hp : Prob p) (hq : Prob q) (i j : D)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ k, p k = t * q k + (1-t)*q (Equiv.swap i j k)) : Protocol q p := by
  apply permutations hp hq (fun b : Bool => if b then 1-t else t) ?_
    (fun b => if b then Equiv.swap i j else Equiv.refl D)
  · intro k
    simp [he,add_comm]
  · refine ⟨?_,by simp⟩
    rintro (_|_) <;> simp [ht.1,ht.2]

end
end Theory.SchmidtProtocol
