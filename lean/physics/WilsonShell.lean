import math.WilsonShell

/-!
# A finite set of directions for comparing a shell from two separated centres

Take the centres at zero and L times the fourth axis. For each
direction we use a normal for separating the shell from the centres
and a direction for moving the far centre. The latter keeps the two
centres separated along its own axis throughout the move.
-/

set_option autoImplicit false

namespace Theory.WilsonShell
noncomputable section
open WilsonAxes Filter Topology Set
open scoped InnerProductSpace

def width : ℝ := 1/100000

theorem width_pos : 0 < width := by norm_num [width]

namespace Sector

variable (i : Sector)

def cap (L : ℝ) (x : Point) : Prop := ‖x‖ ≤ L/8 ∧ width * L ≤ ⟪i.normal,x⟫_ℝ

theorem cover {L : ℝ} (h : 0 < L) {x : Point} (a : L/16 ≤ ‖x‖) (b : ‖x‖ ≤ L/8) :
    ∃ i : Sector, i.cap L x := by
  by_contra d
  have e (j : Sector) : ⟪j.normal,x⟫_ℝ < width * L :=
    lt_of_not_ge (fun k => d ⟨j,b,k⟩)
  have t (i : Fin 4) : (x i)^2 ≤ (L/64)^2 := by
    have f := e east
    have g := e west
    have k := e north
    have l := e south
    have m := e front
    have n := e back
    have u := e forward
    have v := e reverse
    simp only [normal,width,inner_neg_left,axis_dot,tilt_dot] at f g k l m n u v
    fin_cases i <;> apply sq_le_sq' <;> linarith!
  have j := pow_le_pow_left₀ (by positivity) a 2
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four] at j
  simp only [Real.norm_eq_abs,sq_abs] at j
  nlinarith [t 0,t 1,t 2,t 3]

theorem bridge_first {L : ℝ} (h : 0 ≤ L) : i.cap L (i.bridge L) := by
  refine ⟨bridge_norm i.unit_normal i.mate.unit_normal h,?_⟩
  rw [bridge,inner_smul_right,inner_add_right,i.orthogonal,real_inner_self_eq_norm_sq,i.unit_normal]
  unfold width
  linarith

theorem bridge_second {L : ℝ} (h : 0 ≤ L) : i.mate.cap L (i.bridge L) := by
  refine ⟨bridge_norm i.unit_normal i.mate.unit_normal h,?_⟩
  rw [bridge,inner_smul_right,inner_add_right,real_inner_comm i.normal i.mate.normal,
    i.orthogonal,real_inner_self_eq_norm_sq,i.mate.unit_normal]
  unfold width
  linarith

theorem anchor_cap {L : ℝ} (h : 0 ≤ L) : i.mate.cap L (anchor L) := by
  refine ⟨bridge_norm north.unit_normal front.unit_normal h,?_⟩
  cases i <;> simp (config := {decide := true}) [anchor,mate,normal,width] <;> linarith

end Sector

/-- Two comparisons inside caps always lead to the same reference
point, including across the two opposite directions of the fourth
axis. -/
theorem shell {L : ℝ} (h : 0 < L) {K : ℝ} (f : Point → ℝ)
    (b : ∀ i : Sector, ∀ x y, i.cap L x → i.cap L y → |f x - f y| ≤ K)
    {x : Point} (a : L/16 ≤ ‖x‖) (r : ‖x‖ ≤ L/8) :
    |f x - f (Sector.anchor L)| ≤ 2*K := by
  obtain ⟨i,j⟩ := Sector.cover h a r
  have u := b i _ _ j (i.bridge_first h.le)
  have v := b i.mate _ _ (i.bridge_second h.le) (i.anchor_cap h.le)
  exact (abs_sub_le _ _ _).trans ((add_le_add u v).trans_eq (two_mul K).symm)

open Real

def rate (α : ℝ) := α*width/10

theorem rate_pos {α : ℝ} (h : 0 < α) : 0 < rate α :=
  div_pos (mul_pos h width_pos) (by norm_num)

/-- Match the discrete extrapolation order with a continuous
exponential bound. This fixes a positive rate common to all orders
of correlation. -/
theorem select {α : ℝ} (h : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∃ (n : ℕ) (d : ℝ), 0 < d ∧ n*d = L/256 ∧
      exp (-α*(width*L/2)) ≤ (1/32:ℝ)^n ∧ (1/2:ℝ)^n ≤ 2 * exp (-rate α * L) := by
  have p := rate_pos h
  have j : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (log 2 / rate α),eventually_gt_atTop 0] with L u v
  have a : 1 ≤ rate α * L / log 2 :=
    (le_div_iff₀ j).mpr (by rw [one_mul,mul_comm]; exact (div_le_iff₀ p).mp u)
  let n := ⌊rate α * L / log 2⌋₊
  have m : 0 < (n:ℝ) := by exact_mod_cast (Nat.floor_pos.mpr a)
  have b : (n:ℝ) * log 2 ≤ rate α * L :=
    (le_div_iff₀ j).mp (Nat.floor_le (zero_le_one.trans a))
  have c : rate α * L < (n+1:ℝ)*log 2 :=
    (div_lt_iff₀ j).mp (Nat.lt_floor_add_one _)
  have z : exp (-log 2) = 1/2 := by rw [exp_neg,exp_log (by norm_num),one_div]
  refine ⟨n,L/256/n,by positivity,mul_div_cancel₀ _ m.ne',?_,?_⟩
  · rw [show (1/32:ℝ) = (1/2:ℝ)^5 by norm_num,← z,← pow_mul,← exp_natCast_mul,exp_le_exp]
    push_cast
    unfold rate at b
    linarith only [b]
  rw [← z,← exp_natCast_mul]
  have y : 2 * exp (-rate α * L) = exp (log 2 - rate α * L) := by
    rw [sub_eq_add_neg,exp_add,exp_log (by norm_num),neg_mul]
  rw [y,exp_le_exp]
  linarith only [c]

structure Room (L R c : ℝ) : Prop where
  positive : 0 < L
  radius : 0 ≤ R
  margin : 0 < c
  wide : R+c+1 ≤ width*L/2

theorem room {R c : ℝ} (r : 0 ≤ R) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Room L R c := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*(R+c+1)/width)] with L p q
  exact ⟨p,r,hc,by linarith [(div_le_iff₀ width_pos).mp q]⟩

namespace Room

variable {L R c : ℝ} (p : Room L R c)
include p

theorem gap : 1 ≤ width*L/2 ∧ R+c+width*L/2 ≤ width*L := by
  constructor <;> linarith [p.wide,p.radius,p.margin]

theorem first : R ≤ L/4-c ∧ L/8 ≤ L/4-c := by
  have a := p.wide
  unfold width at a
  constructor <;> linarith [p.positive,p.radius]

theorem last (i : Sector) {n : ℕ} {d : ℝ} (e : n*d = L/256) :
    L/4+c+8*n*d ≤ -R + ⟪i.step,L • up⟫_ℝ := by
  rw [inner_smul_right]
  have a := p.wide
  unfold width at a
  linarith [mul_le_mul_of_nonneg_left i.advance p.positive.le,p.positive]

end Room

end
end Theory.WilsonShell
