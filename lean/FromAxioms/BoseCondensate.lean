import FromAxioms.BoseInfrared

/-!
# Condensation from the finite-volume number equation

The total number per volume may approach its target without being
exactly constant. No convergence of the ground density or chemical
potential is assumed. Whenever a fixed positive density remains in
the ground mode, its occupation forces -μ/T to approach zero.
-/
namespace FromAxioms.ModeLattice.Bose
open Filter Topology Real
noncomputable section
variable {T m h ρ : ℝ} {a u : ℕ → ℝ}

def ground (d : ℕ) (m h a b : ℝ) := scale m h d * a^d / (exp b - 1)
def total (d : ℕ) (m h T a b : ℝ) :=
  ground d m h a b + scale m h d * gas d T a b

theorem scale_pos (d : ℕ) (hm : 0 < m) (hh : 0 < h) : 0 < scale m h d := by
  unfold scale
  positivity

theorem pin {d : ℕ} (hd : 0 < d) (ha : ∀ n, 0 < a n) (hl : Tendsto a atTop (𝓝 0))
    (hu : ∀ n, 0 < u n) {r : ℝ} (hr : 0 < r) (m h : ℝ) (hs : 0 < scale m h d) :
    Tendsto (fun n => if r ≤ ground d m h (a n) (u n) then u n else 0)
      atTop (𝓝 0) := by
  have he : Tendsto (fun n => scale m h d * (a n)^d / r) atTop (𝓝 0) := by
    simpa only [zero_pow hd.ne',mul_zero,zero_div] using
      (((hl.pow d).const_mul (scale m h d)).div_const r)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) he
  · split <;> first | exact (hu n).le | exact le_rfl
  split
  · rename_i hn
    have hb := (le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr (hu n)))).mp hn
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u n)] :
      u n ≤ exp (u n)-1) hr.le).trans hb
  · have h' := ha n
    positivity

theorem condensate (ha : ∀ n, 0 < a n) (hl : Tendsto a atTop (𝓝 0))
    (ht : 0 < T) (hm : 0 < m) (hh : 0 < h) (hu : ∀ n, 0 < u n)
    (hn : Tendsto (fun n => total 3 m h T (a n) (u n)) atTop (𝓝 ρ)) :
    Tendsto (fun n => ground 3 m h (a n) (u n)) atTop (𝓝 (max 0 (ρ - cap m h T))) := by
  have hs := scale_pos 3 hm hh
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have e := saturation ha hl ht hm hh (u:=fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
    have lo := (tendsto_const_nhds (x:=(0:ℝ))).max (hn.sub e)
    filter_upwards [lo.eventually_const_lt hr] with n hlt
    refine lt_of_lt_of_le hlt (max_le ?_ ?_)
    · have hp := ha n
      have hb := sub_pos.mpr (one_lt_exp_iff.mpr (hu n))
      unfold ground
      positivity
    · have hc := mul_le_mul_of_nonneg_left (ceiling (d:=3) (ha n) ht (hu n).le) hs.le
      unfold total
      linarith
  · intro r hr
    have hp := (le_max_left _ _).trans_lt hr
    let v (n : ℕ) := if r ≤ ground 3 m h (a n) (u n) then u n else 0
    have hv (n) : 0 ≤ v n := by unfold v; split <;> [exact (hu n).le;exact le_rfl]
    have lim := saturation ha hl ht hm hh hv (pin (by decide) ha hl hu hp m h hs)
    filter_upwards [(hn.sub lim).eventually_lt_const ((le_max_right _ _).trans_lt hr)]
      with n hlt
    by_contra! he
    have he' : v n = u n := if_pos he
    rw [he',total,add_sub_cancel_right] at hlt
    exact he.not_gt hlt

theorem no_condensate {d : ℕ} [NeZero d] (hd : d ≤ 2) (ha : ∀ n, 0 < a n)
    (hl : Tendsto a atTop (𝓝 0)) (ht : 0 < T) (hm : 0 < m) (hh : 0 < h)
    (hu : ∀ n, 0 < u n)
    (hn : Tendsto (fun n => total d m h T (a n) (u n)) atTop (𝓝 ρ)) :
    Tendsto (fun n => ground d m h (a n) (u n)) atTop (𝓝 0) := by
  have hs := scale_pos d hm hh
  apply tendsto_order.mpr
  constructor
  · intro r hr
    refine Eventually.of_forall fun n => hr.trans_le ?_
    have hp := ha n
    have hb := sub_pos.mpr (one_lt_exp_iff.mpr (hu n))
    unfold ground
    positivity
  · intro r hr
    let v (n : ℕ) := if r ≤ ground d m h (a n) (u n) then u n else 0
    have hv (n) : 0 ≤ v n := by unfold v; split <;> [exact (hu n).le;exact le_rfl]
    have lim := infrared hd ht ha hl hv (pin (Nat.pos_of_ne_zero (NeZero.ne d)) ha hl hu hr m h hs)
    filter_upwards [hn.eventually_lt_const (lt_add_one ρ),
      lim.eventually (eventually_ge_atTop ((ρ+1)/scale m h d))] with n hlt hlo
    by_contra! he
    have he' : v n = u n := if_pos he
    change (ρ+1)/scale m h d ≤ gas d T (a n) (v n) at hlo
    rw [he',div_le_iff₀ hs,mul_comm] at hlo
    unfold total at hlt
    linarith
end
end FromAxioms.ModeLattice.Bose
