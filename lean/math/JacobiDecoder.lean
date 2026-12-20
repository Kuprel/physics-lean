import math.JacobiReading

/-!
# A decoder with unknown observation times

Each pair of costs supplies its own time estimate. The two channels
may have different observation times. The same formula works for
every admissible h and error.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Set UnsolvedTargets.MovingProbe

def dial (x : Report) := (x.2-x.1-1)/2
def estimate (x : Report) := 1+(1-x.1)/(dial x)^2
def decoder (x y : Report) := estimate y - 4*estimate x

variable {h ε : ℝ} {a : Run h} {x : Report}

theorem dial_error (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ≤ h^2) (r : a.reports ε x) :
    |dial x - a.t| ≤ 2*h^2 := by
  have q : a.t ∈ Icc 0 (2*h) := ⟨hh.le.trans a.time.1,a.time.2⟩
  have z : |dial x-a.B a.t| ≤ ε := by
    obtain ⟨e,f⟩ := r
    unfold dial
    rw [abs_le] at e f ⊢
    constructor <;> linarith
  have p := pow_le_pow_left₀ q.1 q.2 3
  have t : 2*a.t^3 ≤ h^2 := by
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg h),sq_nonneg h]
  exact (abs_sub_le _ (a.B a.t) _).trans ((add_le_add (z.trans he)
    ((cubic_B a hh hi q).trans t)).trans_eq (by ring))

theorem dial_bounds (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ≤ h^2) (r : a.reports ε x) :
    h/2 ≤ dial x ∧ dial x ≤ 3*h := by
  have e := abs_le.mp (dial_error hh hi he r)
  constructor <;> nlinarith [a.time.1,a.time.2]

theorem dial_square (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ≤ h^2) (r : a.reports ε x) :
    |dial x ^ 2 - a.t^2| ≤ 10*h^3 := by
  obtain ⟨l,u⟩ := dial_bounds hh hi he r
  have e : |dial x+a.t| ≤ 5*h :=
    abs_le.mpr ⟨by linarith [a.time.1],by linarith [a.time.2]⟩
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul e (dial_error hh hi he r) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem numerator_bound (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ≤ h^2)
    (r : a.reports ε x) :
    |1-x.1+(1-a.K 0)*dial x^2| ≤ ε+60*h^3 := by
  have t : a.t ∈ Icc 0 (2*h) := ⟨hh.le.trans a.time.1,a.time.2⟩
  have k : |1-a.K 0| ≤ 2 := by
    have z := a.bounded 0 ⟨le_rfl,by positivity⟩
    rw [abs_le] at z ⊢
    constructor <;> linarith
  have e : |(1-a.K 0)*(dial x^2-a.t^2)| ≤ 20*h^3 := by
    rw [abs_mul]
    exact (mul_le_mul k (dial_square hh hi he r) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have q : |cost a a.t-1-(1-a.K 0)*a.t^2| ≤ 40*h^3 :=
    (quadratic a hh hi t).trans (by linarith [pow_le_pow_left₀ t.1 t.2 3])
  have z : |cost a a.t-x.1| ≤ ε := by rw [abs_sub_comm]; exact r.1
  rw [show 1-x.1+(1-a.K 0)*dial x^2 = cost a a.t-x.1 -
    (cost a a.t-1-(1-a.K 0)*a.t^2)+(1-a.K 0)*(dial x^2-a.t^2) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add z q)) e).trans_eq (by ring))

theorem error (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2))
    (r : a.reports ε x) : |estimate x - a.K 0| ≤ 240*h+4*(ε/h^2) := by
  have p := (dial_bounds hh hi he.2 r).1
  have u : 0 < dial x := (by positivity : 0 < h/2).trans_le p
  have e : estimate x-a.K 0 = (1-x.1+(1-a.K 0)*dial x^2)/dial x^2 := by
    unfold estimate
    field_simp
    ring
  rw [e,abs_div,abs_of_nonneg (sq_nonneg (dial x)),div_le_iff₀ (by positivity)]
  have hp := he.1
  calc
    _ ≤ ε+60*h^3 := numerator_bound hh hi he.2 r
    _ = (240*h+4*(ε/h^2))*(h/2)^2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem guarantee (hh : 0 < h) (hi : h ≤ 1/1000) (he : ε ∈ Icc 0 (h^2)) :
    succeeds h ε (1200*h+20*(ε/h^2)) := by
  refine ⟨decoder,?_⟩
  intro a b x y rx ry
  rw [decoder,density,show estimate y-4*estimate x-(b.K 0-4*a.K 0) =
    estimate y-b.K 0-4*(estimate x-a.K 0) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num)]
  linarith [error hh hi he rx,error hh hi he ry]

end
end Theory.JacobiBounds
