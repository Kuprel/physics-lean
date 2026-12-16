import FromAxioms.ErasureWires

/-!
# Coupling two erasure patterns

At a single use minimize the probability of both receivers keeping
the input, subject to the prescribed marginal probability p of erasure.
Take the product coupling across uses. This is a joint distribution of
flags for the converse argument. It requires no physical copying.
-/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]

def kept (p : ℝ) := max 0 (1-2*p)
def bern (p : ℝ) (b : Bool) := if b then p else 1-p
def coupling (p : ℝ) (s t : Bool) :=
  if s then (if t then p - (1-p-kept p) else 1-p-kept p)
  else if t then 1-p-kept p else kept p

def law (p : ℝ) (s : N → Bool) := ∏ i, bern p (s i)
def joint (p : ℝ) (s t : N → Bool) := ∏ i, coupling p (s i) (t i)
def common (s t : N → Bool) := Fintype.card {i // s i = false ∧ t i = false}

variable {p : ℝ}

omit [DecidableEq N] in
theorem nonnegative (hp : p ∈ Set.Icc (0:ℝ) 1) (s t : N → Bool) :
    0 ≤ joint p s t := by
  apply Finset.prod_nonneg
  intro i _
  unfold coupling kept
  split_ifs <;> simp only [max_def] <;> split_ifs <;> linarith [hp.1,hp.2]

theorem total (p : ℝ) : ∑ s : N → Bool, law p s = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun (_ : N) (b : Bool) => bern p b)]
  simp [bern]

theorem marginal (p : ℝ) (s : N → Bool) : ∑ t, joint p s t = law p s := by
  unfold joint law
  rw [← Fintype.prod_sum (fun (i : N) (b : Bool) => coupling p (s i) b)]
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> simp [coupling,bern]

omit [DecidableEq N] in
theorem symmetric (p : ℝ) (s t : N → Bool) : joint p s t = joint p t s := by
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> cases t i <;> rfl

theorem one_wire (p : ℝ) (j : N) :
    (∑ s : N → Bool, ∑ t, joint p s t * (if s j = false ∧ t j = false then 1 else 0)) =
      kept p := by
  let f := fun (i : N) (a b : Bool) =>
    coupling p a b * (if j = i then (if a = false ∧ b = false then 1 else 0) else 1)
  have he : (∑ s : N → Bool, ∑ t : N → Bool, ∏ i, f i (s i) (t i)) =
      ∏ i, ∑ a, ∑ b, f i a b := by
    rw [Fintype.prod_sum (fun i a => ∑ b, f i a b)]
    exact Finset.sum_congr rfl fun s _ =>
      (Fintype.prod_sum (fun i b => f i (s i) b)).symm
  have hf (i : N) : (∑ a, ∑ b, f i a b) = if j = i then kept p else 1 := by
    by_cases h : j = i <;> simp [f,h,coupling]
  simp_rw [hf] at he
  simpa only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq,joint] using he

def mean (p : ℝ) (f : (N → Bool) → ℝ) := ∑ s, law p s * f s
def both (p : ℝ) (f : (N → Bool) → (N → Bool) → ℝ) := ∑ s, ∑ t, joint p s t * f s t

theorem common_mean (p : ℝ) :
    both (N := N) p (fun s t => common s t) = Fintype.card N * kept p := by
  have he (s t : N → Bool) :
      (common s t : ℝ) = ∑ j, (if s j = false ∧ t j = false then (1:ℝ) else 0) := by
    rw [common,Fintype.card_subtype,Finset.sum_boole]
  simp only [both,he,Finset.mul_sum]
  conv_lhs =>
    enter [2,s]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [one_wire]
  simp

theorem average (hp : p ∈ Set.Icc (0:ℝ) 1) (f : (N → Bool) → ℝ) (a b : ℝ)
    (h : ∀ s t, a * (1 - 6*(f s + f t)) ≤ Real.log 4 + common s t * b) :
    a * (1 - 12*mean p f) ≤ Real.log 4 + Fintype.card N * kept p * b := by
  have hl : both p (fun s (_ : N → Bool) => f s) = mean p f := by
    simp only [both,mean,← Finset.sum_mul,marginal]
  have hr : both p (fun (_ : N → Bool) t => f t) = mean p f := by
    unfold both
    rw [Finset.sum_comm]
    simp_rw [symmetric p]
    exact hl
  have ht : (∑ s : N → Bool, ∑ t, joint p s t) = 1 := by simp_rw [marginal,total]
  have he := Finset.sum_le_sum (s := Finset.univ) fun (s : N → Bool) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun (t : N → Bool) _ =>
      mul_le_mul_of_nonneg_left (h s t) (nonnegative hp s t)
  have hc := common_mean (N := N) p
  unfold both at hc hl hr
  dsimp only at hl hr hc
  simp only [← Finset.sum_mul] at hl
  have pull (w x : ℝ) : w * (a*(6*x)) = a * (6 * (w*x)) := by ring
  simp only [mul_sub,mul_add,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,pull,
    ← mul_assoc _ _ b] at he
  simp only [← Finset.mul_sum,← Finset.sum_mul,ht,hl,hr,hc] at he
  linarith

end
end FromAxioms.Erasure
