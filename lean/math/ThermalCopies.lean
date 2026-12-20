import math.ThermalIsing

/-!
# Any positive number of independent Ising copies

The boundary has one finite pair of occupation sets per copy
and no radial coordinate. A state keeps all the copy labels.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open Real ModularSpectrum

abbrev System (n : ℕ) := Fin n → State

def plus (n : ℕ) (u : System n) := ∑ i, left (u i)

def minus (n : ℕ) (u : System n) := ∑ i, right (u i)

def empty (n : ℕ) : System n := fun _ => vacuum

variable {n : ℕ} {b d c : ℝ}

theorem product_trace (hb : 0 < b) (hd : 0 < d) (n : ℕ) :
    HasSum (weight (plus n) (minus n) b d) (total b d ^ n) := by
  induction n with
  | zero =>
    simpa [weight,plus,minus] using hasSum_unique (weight (plus 0) (minus 0) b d)
  | succ n ih =>
    rw [pow_succ',← (Fin.consEquiv (fun _ : Fin (n+1) => State)).hasSum_iff]
    have a := all_states hb hd
    apply (a.mul ih (summable_mul_of_summable_norm a.summable.norm ih.summable.norm)).congr_fun
    rintro ⟨s,u⟩
    simp only [Function.comp_apply,weight,plus,minus,Fin.consEquiv,Equiv.coe_fn_mk,
      Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← exp_add]
    ring_nf

theorem lower (n : ℕ) (u : System n) :
    -(n:ℝ)/48 ≤ plus n u ∧ -(n:ℝ)/48 ≤ minus n u := by
  have t : ∑ _ : Fin n, (-(1/2)/24:ℝ) = -(n:ℝ)/48 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [← t]
  exact ⟨Finset.sum_le_sum fun i _ => (ising.floor (u i)).1,
    Finset.sum_le_sum fun i _ => (ising.floor (u i)).2⟩

theorem zero_modes (n : ℕ) :
    plus n (empty n) = -(n:ℝ)/48 ∧ minus n (empty n) = -(n:ℝ)/48 := by
  simp only [plus,minus,empty,left,right,ground_side Prod.fst rfl,ground_side Prod.snd rfl,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  constructor <;> ring

/-- Only the label c is supplied. The energy levels are independent of c. -/
def copies (hn : 0 < n) (h : c = n/2) : Spectrum (System n) c where
  p := plus n
  q := minus n
  positive := by rw [h]; positivity
  floor u := by rw [h,show -((n:ℝ)/2)/24 = -n/48 by ring]; exact lower n u
  vac := empty n
  ground := by rw [h,show -((n:ℝ)/2)/24 = -n/48 by ring]; exact zero_modes n
  finite _ _ hb hd := (product_trace hb hd n).summable
  modular _ _ hb hd := by
    rw [partition,partition,(product_trace hb hd n).tsum_eq,
      (product_trace (dual_pos hb) (dual_pos hd) n).tsum_eq,invariant hb hd]

end
end Theory.ThermalCircle
