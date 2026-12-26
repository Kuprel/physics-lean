import Mathlib
import math.Irreducible

/-!
# Zero-field Ising chain with free ends

There are n bonds and n+1 spins. The first spin and the n relative signs
form independent coordinates. The correlation of any two sites is already
independent of the chain length once both sites are present.
-/
namespace Theory.IsingChain
open Real Filter Topology
noncomputable section
variable {n : ℕ}

def spin (b : Bool) : ℝ := if b then 1 else -1
def bond (x : Fin (n+1) → Bool) (i : Fin n) := x i.castSucc == x i.succ
def encode (x : Fin (n+1) → Bool) := (x 0,bond x)

theorem coordinates : Function.Bijective (encode (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [pow_succ,mul_comm]⟩
  intro x y eq
  have first : x 0 = y 0 := congrArg Prod.fst eq
  have same : bond x = bond y := congrArg Prod.snd eq
  funext i
  induction i using Fin.induction with
  | zero => exact first
  | succ j ih =>
    have b := congrFun same j
    unfold bond at b
    rw [ih] at b
    revert b
    cases y j.castSucc <;> cases x j.succ <;> cases y j.succ <;> decide

theorem pair (x : Fin (n+1) → Bool) (i : Fin n) :
    spin (bond x i) = spin (x i.castSucc) * spin (x i.succ) := by
  unfold bond
  cases x i.castSucc <;> cases x i.succ <;> norm_num [spin]

def energy (J : ℝ) (x : Fin (n+1) → Bool) :=
  -J * ∑ i : Fin n, spin (x i.castSucc) * spin (x i.succ)

def Z (n : ℕ) (β J : ℝ) := ∑ x : Fin (n+1) → Bool, exp (-β * energy J x)

theorem weights (β J : ℝ) (x : Fin (n+1) → Bool) :
    exp (-β * energy J x) = ∏ i, exp (β*J*spin (bond x i)) := by
  simp only [energy,pair,← Real.exp_sum,← Finset.mul_sum]
  congr 1
  ring

theorem factorization (f : Fin n → Bool → ℝ) :
    (∑ x : Fin (n+1) → Bool, ∏ i, f i (bond x i)) = 2 * ∏ i, ∑ b, f i b := by
  let e := Equiv.ofBijective encode (coordinates (n := n))
  have h := e.sum_comp (fun z => ∏ i, f i (z.2 i))
  change (∑ z, ∏ i, f i ((e z).2 i)) = _
  rw [h,Fintype.sum_prod_type,Fintype.sum_bool,← two_mul,Fintype.prod_sum]

theorem partition (n : ℕ) (β J : ℝ) : Z n β J = 2 * (2 * cosh (β*J))^n := by
  unfold Z
  simp only [weights]
  rw [factorization (fun _ b => exp (β*J*spin b))]
  simp [spin,cosh_eq,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]

def segment (n a b : ℕ) := Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b)

/-- Internal spins occur twice, leaving just the two endpoints. -/
theorem telescope (x : Fin (n+1) → Bool) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    (segment n a b).card = b-a ∧
    ∏ i ∈ segment n a b, spin (bond x i) =
      spin (x ⟨a,by omega⟩) * spin (x ⟨b,by omega⟩) := by
  induction b,hab using Nat.le_induction with
  | base =>
    have e : segment n a a = ∅ := by
      ext i
      simp [segment]
    rw [e,Finset.card_empty,Nat.sub_self,Finset.prod_empty]
    cases x ⟨a,by omega⟩ <;> norm_num [spin]
  | succ b hab ih =>
    let j : Fin n := ⟨b,by omega⟩
    have e : segment n a (b+1) = insert j (segment n a b) := by
      ext i
      simp [segment,j,Fin.ext_iff]
      omega
    have h : j ∉ segment n a b := by simp [segment,j]
    obtain ⟨c,eq⟩ := ih (by omega)
    rw [e,Finset.card_insert_of_notMem h,c,Finset.prod_insert h,eq,pair]
    refine ⟨by omega,?_⟩
    have unit : spin (x j.castSucc)^2 = 1 := by cases x j.castSucc <;> norm_num [spin]
    change spin (x j.castSucc) * spin (x j.succ) *
        (spin (x ⟨a,_⟩) * spin (x j.castSucc)) = spin (x ⟨a,_⟩) * spin (x j.succ)
    linear_combination spin (x ⟨a,by omega⟩) * spin (x j.succ) * unit

def corr (β J : ℝ) (a b : Fin (n+1)) :=
  (∑ x : Fin (n+1) → Bool, (spin (x a) * spin (x b)) * exp (-β * energy J x)) / Z n β J

theorem correlation (β J : ℝ) (a b : Fin (n+1)) (hab : a ≤ b) :
    corr β J a b = tanh (β*J) ^ (b.val-a.val) := by
  let S := segment n a.val b.val
  let f := fun (i : Fin n) (z : Bool) =>
    (if i ∈ S then spin z else 1) * exp (β*J*spin z)
  have fac (x : Fin (n+1) → Bool) :
      spin (x a) * spin (x b) * exp (-β * energy J x) = ∏ i, f i (bond x i) := by
    unfold f
    rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,weights]
    exact congrArg (fun z => z * _) (telescope x a b hab (by omega)).2.symm
  have e (i : Fin n) : ∑ z, f i z =
      (if i ∈ S then tanh (β*J) else 1) * (2*cosh (β*J)) := by
    rw [tanh_eq_sinh_div_cosh]
    by_cases h : i ∈ S
    · simp only [Fintype.sum_bool,f,ite_eq_left h,spin,ite_true,Bool.false_eq_true,ite_false,
        mul_one,mul_neg,neg_mul,one_mul]
      have hc := (cosh_pos (β*J)).ne'
      field_simp
      rw [sinh_eq]
      ring
    · simp [f,h,spin,cosh_eq]
      ring
  have card : S.card = b.val - a.val := (telescope (fun _ => true) a b hab (by omega)).1
  unfold corr
  simp only [fac]
  rw [factorization f,partition]
  simp only [e,Finset.prod_mul_distrib,← Finset.prod_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.prod_const,card,Finset.card_univ,Fintype.card_fin]
  have hc := cosh_pos (β*J)
  field_simp
  ring

def density (J β : ℝ) := -log (2*cosh (β*J)) / β
def length (J β : ℝ) := -1 / log (tanh (β*J))

theorem limit (J : ℝ) {β : ℝ} (hb : 0 < β) :
    Tendsto (fun n : ℕ => -log (Z n β J) / (β * (n+1))) atTop (𝓝 (density J β)) := by
  let c := log (2*cosh (β*J))
  have van : Tendsto (fun n : ℕ => ((c-log 2)/β) / (n+1)) atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (a := (n:ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop).const_div_atTop _
  have eq (n : ℕ) : -log (Z n β J) / (β * (n+1)) =
      density J β + ((c-log 2)/β) / (n+1) := by
    rw [partition,log_mul (by norm_num) (by have := cosh_pos (β*J); positivity),log_pow]
    unfold density c
    field_simp
    ring
  simp only [eq]
  simpa using (tendsto_const_nhds (x := density J β)).add van

theorem decay {J β : ℝ} (hj : 0 < J) (hb : 0 < β) (a b : Fin (n+1)) (hab : a ≤ b) :
    0 < length J β ∧ corr β J a b = exp (-(↑(b.val-a.val) : ℝ) / length J β) := by
  have ht : 0 < tanh (β*J) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (mul_pos hb hj)) (cosh_pos _)
  have h := log_neg ht (tanh_lt_one _)
  refine ⟨div_pos_of_neg_of_neg (by norm_num) h, ?_⟩
  rw [correlation β J a b hab,length,div_div_eq_mul_div]
  rw [show -(↑(b.val-a.val) : ℝ) * log (tanh (β*J)) / -1 =
    ↑(b.val-a.val) * log (tanh (β*J)) by ring, exp_natCast_mul, exp_log ht]

theorem analytic {J β : ℝ} (hj : 0 < J) (hb : 0 < β) :
    AnalyticAt ℝ (density J) β ∧ AnalyticAt ℝ (length J) β := by
  have t : AnalyticAt ℝ (fun b => b*J) β := analyticAt_id.mul analyticAt_const
  have c : AnalyticAt ℝ (fun b => cosh (b*J)) β := analyticAt_cosh.comp t
  have s : AnalyticAt ℝ (fun b => sinh (b*J)) β := analyticAt_sinh.comp t
  have a : AnalyticAt ℝ (fun b => tanh (b*J)) β := by
    simp only [tanh_eq_sinh_div_cosh]
    exact s.div c (cosh_pos _).ne'
  have ht : 0 < tanh (β*J) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (mul_pos hb hj)) (cosh_pos _)
  have b : AnalyticAt ℝ (fun z => 2*cosh (z*J)) β := analyticAt_const.mul c
  exact ⟨(b.log (mul_pos zero_lt_two (cosh_pos _))).neg.div analyticAt_id hb.ne',
    analyticAt_const.div (a.log ht) (log_neg ht (tanh_lt_one _)).ne⟩

end
end Theory.IsingChain
