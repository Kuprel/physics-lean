import math.EventHiddenWeight
import math.EventHaloMargin

/-!
# Admissible halo deformations

The multiplier of the optical weight must stay above 399/400.
If its derivative never falls below −1/10000, dominant energy
also persists. Neither upper bound is needed in this test.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics

variable {f : jets 20} {r : ℝ}

def Mild (f : jets 20) := ∀ r, -(1/400) ≤ (f.val r).1

theorem Mild.floor (h : Mild f) (r : ℝ) : 399/400 ≤ factorAt f r := by
  unfold factorAt
  linarith only [h r]

theorem Mild.good (h : Mild f) : Good f :=
  fun r => lt_of_lt_of_le (by norm_num) (h.floor r)

def halo (h : Mild f) := altered Halo.factor f h.good

theorem Mild.upper (h : Mild f) (w : r ∈ window 20) : (halo h).D r ≤ 1.008 :=
  margin w (h.floor r)

theorem outside (h : Mild f) (w : r ∉ window 20) :
    (halo h).D r = Halo.factor.D r ∧ (halo h).E r = Halo.factor.E r :=
  unchanged _ _ (f.property.2.2 r w)

theorem finiteness (h : Mild f) : Clocks.FiniteMass (halo h) := by
  obtain ⟨B,b⟩ := Halo.bounded
  refine ⟨max 21 B,fun r p => ?_⟩
  by_cases w : r ∈ window 20
  · have q := (Optics.peak Halo.model).trans p
    have u := mul_pos (halo h |>.pos r q) (lapse_pos q)
    refine le_max_of_le_left (le_trans ?_ (bounds w).2)
    exact mul_le_of_le_one_right (radial_pos q).le (sub_le_self _ u.le)
  · apply le_max_of_le_right
    rw [Factor.mass,(outside h w).1]
    exact b r p

theorem small (h : Mild f) (F : Flash Halo.model) : (halo h).small F := by
  by_cases w : F.o ∈ window 20
  · have p := F.inner.trans F.span
    have v : Halo.model.F F.x ≤ 16/25 := by
      have q := radial_pos p
      change Halo.f (√(F.o^2)) ≤ _
      rw [sqrt_sq q.le,Halo.f,div_le_iff₀ (by positivity)]
      linarith only [(bounds w).2]
    rw [Factor.small,Flash.orbit,Halo.model.site_q,Exterior.Q]
    have b := mul_nonneg (Halo.model.p_pos.trans F.above).le
      (Halo.model.rising _ (Halo.model.hp.trans F.above).le).le
    exact (mul_le_mul (h.upper w) ((sub_le_self _ b).trans v)
      (Halo.model.intercept_pos F.above).le (by norm_num)).trans_lt (by norm_num)
  rw [Factor.small,(outside h w).1]
  exact Halo.factor.allows Halo.dominant _

theorem energy (h : Mild f) (g : ∀ r, -(1/10000) ≤ (f.val r).2) :
    (halo h).Dominant := by
  intro r p
  by_cases w : r ∈ window 20
  · exact room _ w (h.upper w) (declining w (h.floor r) (g r))
  have e := outside h w
  simp only [Factor.density,Factor.transverse,Factor.pressure,e.1,e.2]
  exact Halo.dominant r p

theorem isolated (h : Mild f) (g : ∀ r, -(1/10000) ≤ (f.val r).2) :
    Clocks.Isolated (halo h) := ⟨Halo.admissible.smooth,energy h g,finiteness h⟩

theorem close (h : Mild f) {δ : ℝ} (d : 0 < δ) (e : δ ≤ 1)
    (z : ∀ r, |(f.val r).1| < δ) (r : ℝ) :
    |(halo h).D r - Halo.factor.D r| < 4*δ := by
  by_cases w : r ∈ window 20
  · have p : √Halo.model.h < r := by norm_num [Halo.model]; linarith only [(bounds w).1]
    have k : (halo h).D r * factorAt f r ^ 2 = Halo.factor.D r :=
      div_mul_cancel₀ _ (sq_pos_of_pos (h.good r)).ne'
    have v : (halo h).D r - Halo.factor.D r =
        -((halo h).D r*(f.val r).1*(2+(f.val r).1)) := by
      rw [← k,factorAt]
      ring
    have x : |2+(f.val r).1| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith only [e,abs_lt.mp (z r)]
    rw [v,abs_neg,abs_mul,abs_mul,abs_of_pos ((halo h).pos _ p)]
    exact (mul_le_mul (mul_le_mul (h.upper w) (z r).le (abs_nonneg _) (by norm_num))
      x (abs_nonneg _) (by positivity)).trans_lt (by linarith)
  rw [(outside h w).1,sub_self,abs_zero]
  positivity

end
end Theory.EventGeometry.Spherical.Radial.Perturb
