import math.EventFiniteForecast

/-!
# Error bars starting at the original probability pairs

A bound on each natural logarithm implies intervals for cosine,
phase and the vertical label. The two entries may err in opposite
directions. Absolute calibration is needed only on the first pair.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

open JacobiEvolution

namespace Errors

def close (p q : Normal.PairRead) (e : ℝ) :=
  |log p.1 - log q.1| ≤ e ∧ |log p.2 - log q.2| ≤ e

def cost (p : Normal.PairRead) := Relational.cost p.1
def low (q : Normal.PairRead) (e : ℝ) := arccos (Normal.cosine q+e/π)/(2*π)
def high (q : Normal.PairRead) (e : ℝ) := arccos (Normal.cosine q-e/π)/(2*π)
def least (q : Normal.PairRead) (e : ℝ) := (max 0 (|Normal.cosine q|-e/π))^2
def most (q : Normal.PairRead) (e : ℝ) := (|Normal.cosine q|+e/π)^2

def zmin (q : Normal.PairRead) (e : ℝ) :=
  (1-most q e)/(cost q+e/π-least q e)
def zmax (q : Normal.PairRead) (e : ℝ) :=
  (1-least q e)/(cost q-e/π-most q e)

variable {p q : Normal.PairRead} {e : ℝ}

theorem cost_bounds (k : close p q e) :
    cost p ∈ Icc (cost q-e/π) (cost q+e/π) := by
  obtain ⟨a,b⟩ := abs_le.mp k.1
  rw [cost,cost,Relational.cost,Relational.cost,mem_Icc,← sub_div,← add_div,
    div_le_div_iff_of_pos_right pi_pos,div_le_div_iff_of_pos_right pi_pos]
  constructor <;> linarith only [a,b]

theorem cos_error (k : close p q e) : |Normal.cosine p - Normal.cosine q| ≤ e/π := by
  obtain ⟨a,b⟩ := abs_le.mp k.1
  obtain ⟨c,d⟩ := abs_le.mp k.2
  rw [abs_le,Normal.cosine,Normal.cosine,Normal.response,Normal.response]
  unfold Relational.cost
  constructor <;> field_simp <;> linarith only [a,b,c,d]

theorem phase_bounds (k : close p q e) :
    Normal.phase p/(2*π) ∈ Icc (low q e) (high q e) := by
  obtain ⟨a,b⟩ := abs_le.mp (cos_error k)
  rw [low,high,Normal.phase]
  exact ⟨div_le_div_of_nonneg_right (Real.arccos_le_arccos (by linarith only [b])) (by positivity),
    div_le_div_of_nonneg_right (Real.arccos_le_arccos (by linarith only [a])) (by positivity)⟩

theorem squared (k : close p q e) :
    Normal.cosine p ^ 2 ∈ Icc (least q e) (most q e) := by
  have a := le_trans (abs_abs_sub_abs_le_abs_sub _ _) (cos_error k)
  obtain ⟨u,v⟩ := abs_le.mp a
  have l : max 0 (|Normal.cosine q|-e/π) ≤ |Normal.cosine p| :=
    max_le (abs_nonneg _) (by linarith only [u])
  have h : |Normal.cosine p| ≤ |Normal.cosine q|+e/π := by linarith only [v]
  rw [least,most,← sq_abs (Normal.cosine p)]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) l 2,pow_le_pow_left₀ (abs_nonneg _) h 2⟩

theorem interval (k : close p q e) (u : most q e < 1) (v : most q e < cost q-e/π) :
    1 / Normal.strength p ∈ Icc (zmin q e) (zmax q e) := by
  obtain ⟨a,b⟩ := squared k
  obtain ⟨c,d⟩ := cost_bounds k
  have l : 0 < cost p-Normal.cosine p^2 := sub_pos.mpr (b.trans_lt (v.trans_le c))
  have t := sub_pos.mpr (b.trans_lt u)
  have x := sub_le_sub d a
  have y := sub_le_sub c b
  rw [zmin,zmax,one_div,Normal.strength,inv_div]
  exact ⟨div_le_div₀ t.le (sub_le_sub_left b 1) l x,
    div_le_div₀ (sub_nonneg.mpr ((a.trans b).trans u.le)) (sub_le_sub_left a 1)
      (sub_pos.mpr v) y⟩

def encloses (a : Reading) (q s : Normal.PairRead) (e : ℝ) :=
  most q e < 1 ∧ most q e < cost q-e/π ∧ a.first ≤ low q e ∧
  a.lo ≤ low s e ∧ high s e ≤ a.hi ∧ a.zlo ≤ zmin q e ∧ zmax q e ≤ a.zhi

theorem valid {G : Exterior} {U : Factor G} {F : Flash G} {r : Pairs}
    {a : Reading} {s : Normal.PairRead} (h : Recorded r U F 0)
    (k : close (r 0) q e) (b : close (r a.j) s e) (w : encloses a q s e) :
    a.seen U F := by
  obtain ⟨m,n,x,y,z,l,u⟩ := w
  obtain ⟨i,j⟩ := interval k m n
  obtain ⟨f,g⟩ := phase_bounds b
  exact ⟨r,h,x.trans (phase_bounds k).1,⟨y.trans f,g.trans z⟩,l.trans i,j.trans u⟩

end Errors

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
