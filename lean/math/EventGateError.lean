import math.EventGateSlide

/-!
# A finite test with independent gains and log errors

The measured pairs may each have an arbitrary common multiplicative
gain. A separate error is allowed on each natural logarithm.
There is no need to bound the elapsed time reconstruction error.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

namespace Normal
variable {p q : PairRead} {ε : ℝ}

def Errors (ε : ℝ) (p q : PairRead) :=
  0 < q.1 ∧ 0 < q.2 ∧ ∃ c : ℝ, |log q.1-log p.1-c| ≤ ε ∧ |log q.2-log p.2-c| ≤ ε

theorem Errors.exact (a : 0 < p.1 ∧ 0 < p.2) (e : 0 ≤ ε) : Errors ε p p :=
  ⟨a.1,a.2,0,by simpa using e,by simpa using e⟩

theorem Errors.shared (a : 0 < p.1 ∧ 0 < p.2) (e : 0 ≤ ε) {g : ℝ} (v : 0 < g) :
    Errors ε p (g*p.1,g*p.2) := by
  refine ⟨mul_pos v a.1,mul_pos v a.2,log g,?_,?_⟩
  · simpa [log_mul v.ne' a.1.ne'] using e
  · simpa [log_mul v.ne' a.2.ne'] using e

theorem Errors.log_ratio (h : Errors ε p q) (a : 0 < p.1 ∧ 0 < p.2) :
    |log (ratio q) - log (ratio p)| ≤ 2*ε := by
  obtain ⟨l,m,c,u,w⟩ := h
  rw [ratio,ratio,log_div m.ne' l.ne',log_div a.2.ne' a.1.ne']
  rw [abs_le] at u w ⊢
  constructor <;> linarith only [u,w]

theorem Errors.upper (h : Errors ε p q) (a : 0 < p.1 ∧ 0 < p.2) {u : ℝ}
    (k : ratio q < exp (u-2*ε)) : ratio p < exp u := by
  rw [← log_lt_log_iff (show 0 < ratio q from div_pos h.2.1 h.1) (exp_pos _),log_exp] at k
  rw [← log_lt_log_iff (show 0 < ratio p from div_pos a.2 a.1) (exp_pos _),log_exp]
  linarith only [k,(abs_le.mp (h.log_ratio a)).1]

theorem Errors.lower (h : Errors ε p q) (a : 0 < p.1 ∧ 0 < p.2) {u : ℝ}
    (k : ratio p < exp u) : ratio q < exp (u+2*ε) := by
  rw [← log_lt_log_iff (show 0 < ratio p from div_pos a.2 a.1) (exp_pos _),log_exp] at k
  rw [← log_lt_log_iff (show 0 < ratio q from div_pos h.2.1 h.1) (exp_pos _),log_exp]
  linarith only [k,(abs_le.mp (h.log_ratio a)).2]

end Normal

namespace Radial.Factor

variable {G : Exterior} (U : Factor G) (F : Flash G) (h : U.small F)
  {δ ε : ℝ} {n j : ℕ} {Q B : Mat} {x y : Normal.PairRead}

theorem noisy (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q) (a : Normal.Aligned B)
    (k : 3*n+4 ≤ 2*j)
    (r : Normal.Errors ε (U.counterPair F h Q δ j) x)
    (s : Normal.Errors ε (U.coPair F h B δ n) y)
    (v : Normal.ratio x < exp (-2*π-2*ε)) :
    Normal.ratio y < exp (-π+2*ε) :=
  s.lower (Normal.positive_pair _ _ _)
    (U.four_ratios F h d o a k (r.upper (Normal.positive_pair _ _ _) v))

theorem finite_test (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q) (a : Normal.Aligned B)
    (r : Normal.Errors 0.04 (U.counterPair F h Q δ 2) x)
    (s : Normal.Errors 0.04 (U.coPair F h B δ 0) y)
    (v : Normal.ratio x < exp (-2*π-0.08)) :
    Normal.ratio y < exp (-π+0.08) := by
  have e : (0.08:ℝ) = 2*0.04 := by norm_num
  rw [e] at v ⊢
  exact U.noisy F h d o a (by decide) r s v

end Radial.Factor
end
end Theory.EventGeometry.Spherical
