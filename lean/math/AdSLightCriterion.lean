import math.AdSTransit

/-!
# U32 is equivalent to arbitrarily delayed radial light crossings

In a single evolving solution time an inward ray from 2x to x by
the proper time at 4x, using the two time slices of the crossing.
An arbitrarily large ratio of this time to x is necessary and
sufficient in the small-data limit.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {s : Evolution} {a T x R ε : ℝ} {r : ℝ → ℝ}

theorem crossing_rate (h : s.solves T) (l : 0 < x) (b : 4*x ≤ 1) (c : Crossing s a T x r)
    (w : R*x < observerTime s (4*x) T - observerTime s (4*x) a) :
    ∃ t ∈ Ioo a T, R*s.speed (t,r t) < lapseAt s (4*x) t := by
  obtain ⟨t,z,d⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (observerTime s (4*x)) (lapseAt s (4*x)) c.start_time.2
    (fun y _ => (observer_rate s (4*x) y).continuousAt.continuousWithinAt)
    (fun y _ => observer_rate s (4*x) y)
    r (fun y => -s.speed (y,r y))
    (fun y q => (c.inward y q).continuousAt.continuousWithinAt)
    (fun y q => c.inward y (Ioo_subset_Icc_self q))
  rw [c.finish,c.start] at d
  have p := Ioo_subset_Icc_self z
  have q := speed_pos h (c.valid p) (Ioo_subset_Icc_self (inner_space l
    (by linarith only [b,l]) (c.annulus t p)))
  refine ⟨t,z,?_⟩
  apply lt_of_mul_lt_mul_left _ l.le
  linarith only [d,mul_lt_mul_of_pos_right w q]

def waitFactor (ε : ℝ) := exp (log (16*4^2)/ε) / (√ε/2)

theorem waitFactor_pos (v : 0 < ε) : 0 < waitFactor ε := by unfold waitFactor; positivity

theorem small_of_transit (h : s.solves T) (l : 0 < x) (b : 4*x ≤ 1)
    (c : Crossing s a T x r) (v : 0 < ε)
    (w : waitFactor ε * x < observerTime s (4*x) T - observerTime s (4*x) a) :
    ∃ t ∈ Ioo a T, ∃ y ∈ Icc x (4*x), s.A (t,y) < ε := by
  obtain ⟨t,z,d⟩ := crossing_rate h l b c w
  have p := Ioo_subset_Icc_self z
  have j := c.annulus t p
  have u := c.valid p
  have g := inner_space l (by linarith only [b,l]) j
  have q := small_radius (by positivity) b
  refine ⟨t,z,?_⟩
  rcases lt_or_ge (s.A (t,4*x)) ε with m|m
  · exact ⟨_,⟨by linarith only [l],le_rfl⟩,m⟩
  have s₀ : 0 < √ε/2 := by positivity
  have y := (mul_lt_mul_of_pos_left d s₀).trans_le (observer_le_speed h u q b m)
  rw [waitFactor,← mul_assoc,mul_div_cancel₀ _ s₀.ne'] at y
  obtain ⟨i,o,k⟩ := speed_witness h u g q (L := 4) (by linarith only [j.2,l]) b
    (by linarith only [j.1]) v y
  exact ⟨i,⟨j.1.trans o.1.le,o.2.le⟩,k⟩

theorem light_criterion : UnsolvedTargets.nonlinearAdSConcentration ↔
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ T : ℝ, 0 < T ∧ ∃ s : Evolution, s.solves T ∧ s.small k ε ∧
        ∃ x : ℝ, 0 < x ∧ 4*x < ε ∧ 4*x ≤ 1 ∧ ∃ a r, Crossing s a T x r ∧
          R*x < observerTime s (4*x) T - observerTime s (4*x) a := by
  constructor
  · intro claim k ε e R _
    let v := min (min (ε/16) (1/16)) (exp (-(16*R/3)))
    have g : 0 < v := by unfold v; positivity
    obtain ⟨T,t,s,h,j,x,p,w⟩ := claim (max k 2) v g
    have u : v ≤ ε/16 := le_trans (min_le_left _ _) (min_le_left _ _)
    have q : v ≤ 1/16 := le_trans (min_le_left _ _) (min_le_right _ _)
    have f := near_center h (right_mem_Icc.mpr t.le) p j (le_max_right _ _) g
      (w.trans_le (by linarith only [q]))
    have b : 4*x ≤ 1 := by linarith only [q,f]
    obtain ⟨a,r,c⟩ := incoming_crossing h t j p.1 (by linarith only [b])
      (by linarith only [w,q])
    exact ⟨T,t,s,h,fun y m => ⟨(j y m).1,fun i o =>
      ((j y m).2 i (o.trans (le_max_left _ _))).trans (by linarith only [u,e])⟩,
      x,p.1,by linarith only [u,f],b,a,r,c,long_crossing h p.1 b c
        (w.trans_le (min_le_right _ _))⟩
  intro claim k ε e
  obtain ⟨T,_,s,h,j,x,l,_,b,a,r,c,w⟩ := claim k ε e (waitFactor ε) (waitFactor_pos e)
  obtain ⟨t,z,y,m,u⟩ := small_of_transit h l b c e w
  exact ⟨t,c.start_time.1.trans z.1,s,fun v o => h v (Icc_subset_Icc le_rfl z.2.le o),j,
    y,small_radius (l.trans_le m.1) (m.2.trans b),u⟩

end
end Theory.AdSConcentration
