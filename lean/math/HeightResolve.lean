import math.HeightPanel

/-!
# A nonzero slope gives a detectable signal at all sufficiently large finite heights
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {p : ℝ → Panel} {c : ℝ}

def Resolved (P : Panel) : Prop :=
  P.complete ∧ P.det ≠ 0 ∧ P.read = some P.ratio ∧ 1 < P.ratio.re ∧
    ‖P.y‖^2 * ‖P.z‖^2 < ‖P.x‖^2 * ‖P.w‖^2

theorem visible {P : Panel} (h : P.complete) (u : 1 < P.ratio.re) : Resolved P := by
  have a : P.ratio ≠ 1 := by
    intro v
    rw [v,Complex.one_re] at u
    exact lt_irrefl _ u
  refine ⟨h,mt (P.test h).mp a,P.present h,u,?_⟩
  have t := u.trans_le (Complex.re_le_norm _)
  have d : 0 < ‖P.y‖^2 * ‖P.z‖^2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h.2.1))
      (sq_pos_of_pos (norm_pos_iff.mpr h.2.2.1))
  rw [← one_lt_div d,P.power_ratio]
  nlinarith

theorem detected (h : Expansion (fun y => (p y).ratio) 1 c)
    (hc : 0 < c) (a : ∀ᶠ y in atTop, (p y).complete) :
    ∀ᶠ y in atTop, Resolved (p y) := by
  rw [Expansion,mul_one] at h
  have t := Complex.continuous_re.continuousAt.tendsto.comp h
  rw [Complex.ofReal_re] at t
  filter_upwards [a,t.eventually (lt_mem_nhds hc)] with y hy t
  apply visible hy
  simp only [Function.comp_apply,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    Complex.sub_re,Complex.one_re] at t
  exact sub_pos.mp (pos_of_mul_pos_right t (sq_nonneg _))

theorem power_growth (h : Expansion (fun y => (p y).ratio) 1 c) :
    Tendsto (fun y : ℝ => y^2 * (‖(p y).ratio‖^2-1)) atTop (𝓝 (2*c)) := by
  have t := h.limit
  rw [Expansion,mul_one] at h
  have a := (Complex.continuous_re.continuousAt.tendsto.comp h)
  have b := Complex.continuous_re.continuousAt.tendsto.comp
    (h.mul (continuous_star.continuousAt.tendsto.comp t))
  have d := a.add b
  simp only [Function.comp_apply,star_one,mul_one,Complex.ofReal_re] at d
  rw [← two_mul] at d
  apply d.congr
  intro y
  rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_pow (r := y),Complex.re_ofReal_mul,
    mul_assoc,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_im,Complex.one_re,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

end
end Theory.Giant.Sea.Height
