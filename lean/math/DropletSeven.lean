import math.DropletSevenWitness

/-!
# Seven readings rule out every nonnegative radial law at rank seven

There is a common independent gain for each of orders two and three.
The two order-three readings link the two parity chains and fix their
relative scales. No order-one reading or charge-one moment is used.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe MeasureTheory

def seven : Finset (ℕ × ℕ) := {(2,2),(4,2),(5,2),(6,2),(7,2),(7,3),(6,3)}

theorem legal : allowed 7 seven ∧ seven.card = 7 := by
  constructor
  · intro z hz
    simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h|h|h|h|h|h <;> subst z <;> decide
  decide

theorem normalize {N i q : ℕ} {g : ℕ → ℝ} {μ : Measure ℝ} (p : ∀ j, 0 < moment μ j)
    {s : Finset (ℕ × ℕ)} (a : allowed N s)
    (f : ∀ z ∈ s, g z.2 * (moment μ (N-z.1+z.2) / moment μ (N-z.1)) =
      column N (z.1-z.2) / column N z.1)
    (hi : i ≤ N) (hz : (N-i,q) ∈ s) :
    g q * (moment μ (i+q) / column N (N-(i+q))) = moment μ i / column N (N-i) := by
  have b := a _ hz
  have e := f _ hz
  dsimp at b e
  rw [Nat.sub_sub_self hi,Nat.sub_sub] at e
  have u := positive (N := N) (k := N-i) (by omega) (by omega)
  have v := positive (N := N) (k := N-(i+q)) (by omega) (by omega)
  rw [← mul_div_assoc,div_eq_div_iff (p i).ne' u.ne'] at e
  rw [← mul_div_assoc,div_eq_div_iff v.ne' u.ne',e,mul_comm _ (moment μ i)]

theorem no_seven : ¬fits 7 seven := by
  rintro ⟨μ,g,hμ,h,hg,f⟩
  have a : Law μ := ⟨hμ,fun i => (h i).1,fun i => (h i).2⟩
  let m := fun i => column 7 (7-i)
  let r := fun i => moment μ i / m i
  have p (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) : 0 < m i :=
    positive (by omega) (by omega)
  have eq (i q : ℕ) (hi : i ≤ 7) (hz : (7-i,q) ∈ seven) : g q*r (i+q) = r i :=
    normalize a.pos legal.1 f hi hz
  obtain ⟨b,hb,hb'⟩ := calibrate (hg 2) (hg 3) (r := r)
    (div_pos (a.pos _) (p 4 (by decide) (by decide)))
    (eq 0 2 (by decide) (by decide)) (eq 1 2 (by decide) (by decide))
    (eq 2 2 (by decide) (by decide)) (eq 3 2 (by decide) (by decide))
    (eq 5 2 (by decide) (by decide)) (eq 0 3 (by decide) (by decide))
    (eq 1 3 (by decide) (by decide))
  have e (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) : b^i*moment μ i = r 0*m i := by
    rw [← hb' i hi ne,mul_assoc]
    exact congrArg (b^i * ·) (div_mul_cancel₀ _ (p i hi ne).ne').symm
  have k : test (fun i => b^i * moment μ i) = r 0*test m := by
    rw [← scale_test]
    simp only [test,e 0 (by decide) (by decide),e 1 (by decide) (by decide),e 2 (by decide) (by decide),
      e 3 (by decide) (by decide),e 4 (by decide) (by decide),e 5 (by decide) (by decide),
      e 7 (by decide) (by decide)]
  have d : test m < 0 := negative.trans_lt (by norm_num)
  have g0 : 0 < r 0 := div_pos (a.pos _) (p 0 (by decide) (by decide))
  exact (mul_neg_of_pos_of_neg g0 d).not_ge (k ▸ a.test_nonneg hb)

end
end Theory.Droplet.MomentFit
