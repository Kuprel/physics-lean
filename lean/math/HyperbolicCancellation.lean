import math.HyperbolicEnergy

/-!
# Mesh-independent bounds by symmetry

The main term is paired with its transpose before taking an absolute
value. The divided difference then falls on the coefficient. For a
lower-order term differentiate a translated correlation instead.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {K : Set Space} {f g c : Scalar} {t C h : ℝ} {k : Index}

theorem weighted_delta (hk : IsCompact K) (hf : Localized K f)
    (hg : Localized K g) (hs : ContDiff ℝ ∞ c)
    (hc : 0 ≤ C) (hz : ∀ x, |c (t,x)| ≤ C) (hh : 0 < h) (k) :
    |pair t f (c * delta h k g)| ≤ C*(mass t f + mass t (dir (axis k) g)) := by
  have m := mean_bound (correlation hk (hf.mul hs) hg.smooth t k)
    (fun s => by
      rw [← pair_mul]
      exact weighted hk hf (hg.diff hk _) hc hz s k) h (-h)
  rw [pair_mul,pair_delta hk (hf.mul hs) hg.smooth,abs_div,abs_of_pos (by positivity : 0 < 2*h)]
  rw [div_le_iff₀ (by positivity : 0 < 2*h)]
  simpa only [show h- -h = 2*h by ring,abs_of_pos (by positivity : 0 < 2*h)] using m

theorem move_bound (hs : ContDiff ℝ ∞ c) (hz : ∀ x, |dir (axis k) c (t,x)| ≤ C)
    (s x) : |(c - move s k c) (t,x)| ≤ C * |s| := by
  have m := mean_bound (move_derivative hs (t,x) k)
    (fun a => by rw [move_at]; exact hz _) 0 s
  simpa only [move_zero,Pi.sub_apply,zero_sub,abs_neg] using m

theorem shift_defect (hk : IsCompact K) (hf : Localized K f)
    (hg : Localized K g) (hs : ContDiff ℝ ∞ c)
    (hc : 0 ≤ C) (hz : ∀ x, |dir (axis k) c (t,x)| ≤ C) (s) :
    |pair t (f*c) (move s k g) - pair t f (move s k (g*c))| ≤
      C * |s| * (mass t f + mass t g) := by
  rw [← pair_mul,← pair_sub (g:=c * move s k g) (z:=move s k (g*c)) hk hf
    (hs.mul (smooth_translate hg.smooth _)) (smooth_translate (hg.smooth.mul hs) _)]
  have e : c * move s k g - move s k (g*c) = (c - move s k c) * move s k g := by
    funext p
    simp only [Pi.mul_apply,Pi.sub_apply,move,translate]
    ring
  rw [e]
  exact weighted hk hf hg (by positivity) (move_bound hs hz s) s k

theorem symmetric_pair (hk : IsCompact K) (hf : Localized K f)
    (hg : Localized K g) (hs : ContDiff ℝ ∞ c) (hc : 0 ≤ C)
    (hz : ∀ x, |dir (axis k) c (t,x)| ≤ C) (hh : 0 < h) :
    |pair t f (c * delta h k g) + pair t g (c * delta h k f)| ≤
      C * (mass t f + mass t g) := by
  rw [pair_mul,pair_mul,skew_delta hk (hg.mul hs) hf,
    pair_delta hk (hf.mul hs) hg.smooth,pair_delta (g:=g*c) hk hf (hg.smooth.mul hs),
    ← sub_eq_add_neg,← sub_div,sub_sub_sub_comm,abs_div,abs_of_pos (by positivity : 0 < 2*h)]
  rw [div_le_iff₀ (by positivity : 0 < 2*h)]
  refine (abs_sub _ _).trans ((add_le_add (shift_defect hk hf hg hs hc hz h)
    (shift_defect hk hf hg hs hc hz (-h))).trans ?_)
  rw [abs_neg,abs_of_pos hh]
  exact le_of_eq (by ring)

end
end Theory.Hyperbolic
