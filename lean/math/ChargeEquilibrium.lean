import math.ChargePenalty
import math.ChargeSectors

/-!
# Unsigned entropy from a positive finite-window partition function

An exact alternative test for U31 takes rank large at a fixed penalty,
then increases the penalty. This formulation needs no canonical saddle,
differentiability of the limiting pressure, or absence of a phase transition.
The basis and the two parities are unchanged.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {δ d t ε : ℝ}

theorem double (S : ℝ) (b : 0 < ε) :
    ∀ᶠ N in atTop, growth S N + growth S N < growth (S+ε) N := by
  filter_upwards [cheap b,eventually_ge_atTop 1] with N k n
  have m : 2 ≤ cost N := by
    unfold cost
    exact le_trans (by decide : 2 ≤ (10*1^2+1)^5)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left n 2)) _) _)
  have r : (2:ℝ) < growth ε N := lt_of_le_of_lt (by exact_mod_cast m) k
  rw [growth_add,← mul_two]
  exact mul_lt_mul_of_pos_left r (growth_pos _ _)

def penaltyLaw (f : localFinite Q) : Prop :=
  ∃ d : ℝ, ∃ u : 0 < d, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ᶠ N in atTop,
    growth (entropy-ε) N < Z f u t N ∧ Z f u t N < growth (entropy+ε) N

theorem to_penalty (f : localFinite Q) (l : law (fun N δ => count Q N δ)) :
    penaltyLaw f := by
  obtain ⟨d,b,p⟩ := l 1 one_pos
  have u := half_pos b
  have j := p (d/2) ⟨u,half_lt_self b⟩
  refine ⟨d/2,u,fun ε e => ?_⟩
  obtain ⟨a,r,k⟩ := l (ε/2) (half_pos e)
  let δ := min (a/2) (d/2)
  have m : 0 < δ := lt_min (half_pos r) u
  have w : δ < a := (min_le_left _ _).trans_lt (half_lt_self r)
  filter_upwards [eventually_gt_atTop (1/δ)] with t g
  have t₀ := (one_div_pos.mpr m).trans g
  let y := min δ (ε/(10*t))
  have h : 0 < y := lt_min m (by positivity)
  have o : y ≤ δ := min_le_left _ _
  have z : δ ≤ d/2 := min_le_right _ _
  have v := (le_div_iff₀ (by positivity : 0 < 10*t)).mp
    (show y ≤ ε/(10*t) from min_le_right _ _)
  filter_upwards [j,k δ ⟨m,w⟩, k y ⟨h,o.trans_lt w⟩,eventually_ge_atTop 2,
    double (entropy+ε/2) (half_pos e)] with N j₁ k₁ k₂ n v₂
  constructor
  · have s := mul_lt_mul_of_pos_right k₂.1 (growth_pos (-t*(5*y)) N)
    rw [← growth_add] at s
    exact ((growth_le (by linarith only [v]) _).trans_lt s).trans_le
      (lower f n h (o.trans z) u t₀.le)
  have c := upper f n m z u le_rfl t₀.le
  rw [baseline _ _ n,sub_zero] at c
  have q := mul_lt_mul_of_pos_left j₁.2 (growth_pos (-t*δ) N)
  rw [← growth_add] at q
  have a₁ := q.trans_le (growth_le (show -t*δ+(entropy+1) ≤ entropy+ε/2 by
    linarith only [(div_lt_iff₀ m).mp g,e]) _)
  rw [show entropy+ε/2+ε/2 = entropy+ε by ring] at v₂
  exact c.trans_lt ((add_lt_add k₁.2 a₁).trans v₂)

theorem from_penalty (f : localFinite Q) (l : penaltyLaw f) :
    law (fun N δ => count Q N δ) := by
  obtain ⟨d,u,k⟩ := l
  intro ε e
  obtain ⟨r,p,a⟩ := ((eventually_gt_atTop (0:ℝ)).and (k (ε/2) (half_pos e))).exists
  refine ⟨min d (ε/(10*r)),lt_min u (by positivity),fun δ z => ?_⟩
  obtain ⟨w,y⟩ := lt_min_iff.mp z.2
  have v := (lt_div_iff₀ (by positivity : 0 < 10*r)).mp y
  obtain ⟨t,q,b⟩ := ((eventually_gt_atTop (r+2*ε/δ)).and (k (ε/2) (half_pos e))).exists
  have g : r ≤ t := (le_add_of_nonneg_right (by have := z.1; positivity)).trans q.le
  have j := (div_lt_iff₀ z.1).mp (show 2*ε/δ < t-r by linarith only [q])
  filter_upwards [eventually_ge_atTop 2,a,b,double (entropy-ε) (half_pos e)] with N n l₁ l₂ m
  constructor
  · have c := upper f n z.1 w.le u p.le g
    have s := mul_lt_mul_of_pos_left l₁.2 (growth_pos (-(t-r)*δ) N)
    rw [← growth_add] at s
    have a₁ := s.trans_le (growth_le (show -(t-r)*δ+(entropy+ε/2) ≤ entropy-ε by
      linarith only [j,e]) _)
    rw [show entropy-ε+ε/2 = entropy-ε/2 by ring] at m
    linarith only [m,l₂.1,c,a₁]
  have m := (lower f n z.1 w.le u p.le).trans_lt l₁.2
  apply lt_of_mul_lt_mul_right _ (growth_pos (-r*(5*δ)) N).le
  rw [← growth_add]
  exact m.trans_le (growth_le (by linarith only [v]) _)

theorem penalty_criterion :
    adsBlackHoleDegeneracy Q ↔ ∃ f : localFinite Q, penaltyLaw f := by
  rw [counting]
  exact ⟨fun h => ⟨h.1,to_penalty h.1 h.2⟩,fun ⟨f,l⟩ => ⟨f,from_penalty f l⟩⟩

end
end Theory.ChargeGrowth
