import math.DropletMomentFit

/-!
# The order test for two moments of one empirical probe

For a positive radial law, the ratio of moments q steps apart increases
with the starting exponent. Conversely every ordered pair of positive
ratios can be realized after a single common calibration. A two-atom law
is enough, for any separation of the starting exponents.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe Set

variable {μ : Measure ℝ} {m n q : ℕ}

theorem Law.step (h : Law μ) (m q : ℕ) :
    moment μ (m+q) / moment μ m ≤ moment μ (m+1+q) / moment μ (m+1) := by
  let a := moment μ (m+1) / moment μ m
  have ha : 0 ≤ a := (div_pos (h.pos _) (h.pos _)).le
  have k : 0 ≤ ∫ x : ℝ, (x^(m+q+1) - a*x^(m+q)) -
      a^q*(x^(m+1)-a*x^m) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have w : 0 ≤ (x-a)*(x^q-a^q) := by
      rcases le_total x a with l|l
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx l _))
      exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (pow_le_pow_left₀ ha l _))
    have e : (x^(m+q+1)-a*x^(m+q))-a^q*(x^(m+1)-a*x^m) =
        x^m*((x-a)*(x^q-a^q)) := by rw [pow_succ,pow_succ,pow_add]; ring
    rw [e]
    exact mul_nonneg (pow_nonneg hx m) w
  have t (i : ℕ) : Integrable (fun x => x^(i+1)-a*x^i) μ := (h.finite (i+1)).sub ((h.finite i).const_mul a)
  rw [integral_sub (t _) ((t _).const_mul _),integral_const_mul,
    integral_sub (h.finite _) ((h.finite _).const_mul _),
    integral_sub (h.finite _) ((h.finite _).const_mul _),
    integral_const_mul,integral_const_mul] at k
  change 0 ≤ (moment μ (m+q+1) - a*moment μ (m+q)) -
    a^q * (moment μ (m+1) - a*moment μ m) at k
  have e : a * moment μ m = moment μ (m+1) := div_mul_cancel₀ _ (h.pos m).ne'
  rw [e,sub_self,mul_zero,sub_zero,sub_nonneg,show m+q+1 = m+1+q by omega] at k
  rw [div_le_div_iff₀ (h.pos _) (h.pos _),← e,mul_comm _ (a*_),
    mul_assoc, mul_comm (moment μ m),← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (h.pos _).le

theorem Law.ordered (h : Law μ) (q : ℕ) : Monotone fun i => moment μ (i+q) / moment μ i :=
  monotone_nat_of_le_succ (fun i => h.step i q)

theorem necessary {N k l : ℕ} (h : fits N {(k,q),(l,q)}) (d : l ≤ k) :
    target N k q ≤ target N l q := by
  obtain ⟨μ,g,s,m,p,r⟩ := h
  have w : Law μ := ⟨s,fun i => (m i).1,fun i => (m i).2⟩
  have a := r (k,q) (by simp)
  have b := r (l,q) (by simp)
  unfold target
  dsimp at a b
  rw [← a,← b]
  exact mul_le_mul_of_nonneg_left (w.ordered q (Nat.sub_le_sub_left d N)) (p q).le

/-- Unnormalized moments of two atoms at 1 and t. -/
def line (m : ℕ) (t : ℝ) (j : ℕ) := t^(m+1) + t^j

variable {A B t : ℝ}

theorem line_pos (m j : ℕ) (ht : 1 ≤ t) : 0 < line m t j := by
  have : 0 < t := by linarith
  unfold line
  positivity

theorem line_real (m : ℕ) (ht : 1 ≤ t) : Represents (line m t) := by
  have p : 0 < t := by linarith
  unfold line
  simpa using
    (atom (a := t^(m+1)) (x := 1) (by positivity) zero_lt_one).add (atom zero_lt_one p)

def compare (m n q : ℕ) (A B t : ℝ) :=
  A * line m t (n+q) * line m t m - B * line m t (m+q) * line m t n

theorem line_large (hm : m < n) (hq : 0 < q) (ha : 0 < A) (hab : A ≤ B)
    (ht : 1 ≤ t) (hs : A*t = 4*B) : 0 ≤ compare m n q A B t := by
  have hb := ha.trans_le hab
  have p : 0 < t := by linarith
  have l : line m t n ≤ 2*t^n := by
    unfold line
    linarith [pow_le_pow_right₀ ht (show m+1 ≤ n from hm)]
  have r : line m t (m+q) ≤ 2*t^(m+q) := by
    unfold line
    linarith [pow_le_pow_right₀ ht (show m+1 ≤ m+q by omega)]
  rw [compare,sub_nonneg]
  have d : t^(m+1) ≤ line m t m := le_add_of_nonneg_right (by positivity)
  have e : t^(n+q) ≤ line m t (n+q) := le_add_of_nonneg_left (by positivity)
  have b := line_pos m (m+q) ht
  have c := line_pos m n ht
  have y := line_pos m (n+q) ht
  calc
    _ ≤ B*(2*t^(m+q))*(2*t^n) := by gcongr
    _ = A*t^(n+q)*t^(m+1) := by
      rw [pow_add,pow_add,pow_succ]
      linear_combination -(t^n*t^m*t^q)*hs
    _ ≤ _ := by gcongr

theorem two_ratios (hm : m < n) (hq : 0 < q) (ha : 0 < A) (hab : A ≤ B) :
    ∃ (f : ℕ → ℝ) (g : ℝ), Represents f ∧ 0 < g ∧
      g*(f (m+q)/f m) = A ∧ g*(f (n+q)/f n) = B := by
  have ht : 1 ≤ 4*B/A := (one_le_div ha).mpr (by linarith)
  have z : compare m n q A B 1 ≤ 0 := by
    simp only [compare,line,one_pow]
    linarith
  have w := line_large hm hq ha hab ht (show A*(4*B/A) = 4*B by field_simp)
  have c : Continuous (compare m n q A B) := by unfold compare line; fun_prop
  obtain ⟨t,l,e⟩ := intermediate_value_Icc ht c.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨z,w⟩)
  have f := line_pos m m l.1
  have p := line_pos m (m+q) l.1
  have r := line_pos m n l.1
  refine ⟨line m t,A*line m t m / line m t (m+q),line_real m l.1,
    by positivity,by field_simp,?_⟩
  unfold compare at e
  field_simp
  linear_combination e

theorem pair_iff {N k l : ℕ} (a : allowed N {(k,q),(l,q)}) (d : l ≤ k) :
    fits N {(k,q),(l,q)} ↔ target N k q ≤ target N l q := by
  refine ⟨fun h => necessary h d,?_⟩
  intro h
  rcases d.eq_or_lt with e|e
  · subst l
    exact singleton a (by simp)
  have u := a (k,q) (by simp)
  have v := a (l,q) (by simp)
  dsimp at u v
  obtain ⟨f,g,hf,hg,b,c⟩ := two_ratios (m := N-k) (n := N-l) (q := q)
    (by omega) (by omega) (target_pos u.1 u.2.1 u.2.2.1 u.2.2.2) h
  refine realize hf (g := fun _ => g) (fun _ => hg) ?_
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact b
  exact c

theorem no_common_order {N k l p : ℕ} (a : allowed N {(k,q),(l,p)}) (h : q ≠ p) :
    fits N {(k,q),(l,p)} := by
  apply gain_only a
  intro i hi j hj e
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all

theorem at_most_two {N : ℕ} {s : Finset (ℕ × ℕ)} (a : allowed N s)
    (l : s.card ≤ 2)
    (h : ∀ k i q, allowed N {(k,q),(i,q)} → i ≤ k → target N k q ≤ target N i q) :
    fits N s := by
  rcases l.eq_or_lt with e|e
  · obtain ⟨⟨k,q⟩,⟨i,p⟩,_,rfl⟩ := Finset.card_eq_two.mp e
    by_cases b : q = p
    · subst p
      rcases le_total i k with d|d
      · exact (pair_iff a d).mpr (h _ _ _ a d)
      rw [Finset.pair_comm] at a ⊢
      exact (pair_iff a d).mpr (h _ _ _ a d)
    exact no_common_order a b
  exact singleton a (by omega)

end
end Theory.Droplet.MomentFit
