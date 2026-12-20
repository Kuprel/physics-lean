import math.EventTwoForecast
import math.EventNormalTolerance

/-!
# Locating the two-probability reading between the reference clocks

The measured normal tide is A/Q. Its size first places the unlabelled
orbit between the two other orbits. Monotonicity of the area estimate
then tightens both its slope and its intercept.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set

theorem Exterior.q_increasing (G : Exterior) {x y : ℝ} (a : G.p < x) (b : x < y) :
    G.Q x < G.Q y := by
  have v := (G.hp.trans a).le
  have k := (G.strict_support v b).2
  have d := mul_lt_mul_of_pos_left (G.anti v (v.trans b.le) b) (G.p_pos.trans a)
  rw [Exterior.line] at k
  rw [Exterior.Q]
  linarith only [k,d]

namespace Normal

def predicted : Window := ⟨⟨0.0013695,0.001374⟩,⟨0.6665,0.66681⟩⟩

private theorem narrow {v q : ℝ} (a : 0.0020549 ≤ v) (b : v ≤ 0.0020603)
    (p : 0 < q) (k : q < 1) (u : 3.99936 < areaLimit (v*q) q)
    (w : areaLimit (v*q) q < 4.001601) :
    predicted.a.Holds (v*q) ∧ predicted.q.Holds q := by
  have g := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.0020549) a
  have l : 0.6665 ≤ q := by
    by_contra! h
    have d := areaLimit_mono (mul_pos g p)
      (mul_le_mul b h.le p.le (by norm_num)) h.le (by norm_num)
    exact (not_lt.mpr (by norm_num [areaLimit])) (d.trans_lt w)
  have r : q ≤ 0.66681 := by
    by_contra! h
    have d := areaLimit_mono (by norm_num : (0:ℝ) < 0.0020549*0.66681)
      (mul_le_mul a h.le (by norm_num) g.le) h.le k.le
    exact (not_lt.mpr (by norm_num [areaLimit])) (u.trans_le d)
  exact ⟨⟨le_trans (by norm_num : (0.0013695:ℝ) ≤ 0.0020549*0.6665)
      (mul_le_mul a l (by norm_num) g.le),
    le_trans (mul_le_mul b r p.le (by norm_num)) (by norm_num [predicted])⟩,l,r⟩

theorem locate {G : Exterior} {E : Type*} {P : E → Snapshot} {i j : E}
    (f : Fits P G) (n : G.Dominant)
    (a : Forty.first.mid.Covers (P i)) (b : Forty.second.mid.Covers (P j))
    {x : ℝ} (h : G.p < x) (v : 0.0020549 ≤ (G.site x h).vertical)
    (w : (G.site x h).vertical ≤ 0.0020603) :
    f.x i < x ∧ x < f.x j ∧ predicted.a.Holds (G.A x) ∧ predicted.q.Holds (G.Q x) := by
  have u := a.bounds Forty.clear.1.1 Forty.clear.1.2.2.1.le
  have g := b.bounds Forty.clear.2.1 Forty.clear.2.2.2.1.le
  have r := a.1
  have t := a.2
  have l := b.1
  norm_num [Forty.first,Forty.second,Forty.err,Window.around,Band.Holds,Band.relative,
    areaLimit] at u g r t l
  have m := (G.hp.trans h).le
  have q := G.intercept_pos h
  have p := G.intercept_lt h
  have e : (G.site x h).vertical * G.Q x = G.A x := by
    rw [Site.vertical,G.site_q,div_mul_cancel₀ _ q.ne']; rfl
  have d : f.x i < x := by
    apply (G.anti.lt_iff_gt m (f.inside i)).mp
    rw [← f.slope_eq]
    linarith only [r,e,mul_le_mul w p.le q.le (by norm_num)]
  have k : 0.49 < G.Q x := by
    have z := G.q_increasing (f.outer i) d
    rw [← f.intercept_eq] at z
    linarith only [z,t]
  have y : x < f.x j := by
    apply (G.anti.lt_iff_gt (f.inside j) m).mp
    rw [← f.slope_eq]
    linarith only [l,e,mul_le_mul v k.le (by norm_num) (by linarith only [v])]
  have di := G.upper_mono n.1.1 (f.outer i) d.le
  have dj := G.upper_mono n.1.1 h y.le
  rw [← f.size_eq] at di dj
  refine ⟨d,y,?_⟩
  rw [← e]
  apply narrow v w q p
  · rw [e]
    exact lt_of_lt_of_le (by linarith only [u]) di
  · rw [e]
    exact lt_of_le_of_lt dj (by linarith only [g])

end Normal
end
end Theory.EventGeometry.Spherical
