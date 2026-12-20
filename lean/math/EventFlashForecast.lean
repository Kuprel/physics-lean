import math.EventFlashWindows
import math.EventNormalForecast

/-!
# A timed prediction from an untimed survey

No source radius or starting angle is given. Two reference clocks
with finite error budgets and two aligned probabilities at the third
clock predict the early gaps in both streams of a possible flash.
-/
namespace Theory.EventGeometry.Spherical.Optics.Flash
noncomputable section
open Real Set Orbital JacobiEvolution.Coupled

variable {G : Exterior} {E : Type*} {P : E → Snapshot} {i j : E} {Q : Mat} {t d : ℝ}
  (F : Flash G)

theorem range (f : Fits P G) (n : G.Dominant)
    (a : Forty.first.mid.Covers (P i)) (b : Forty.second.mid.Covers (P j))
    (o : Normal.Aligned Q)
    (c : Normal.Close (Normal.zero (Full.sample (F.orbit.experiment Q) t)))
    (e : Normal.Close (Normal.shift (Full.sample (F.orbit.experiment Q) t))) :
    F.Window := by
  obtain ⟨_,⟨_,r⟩,_⟩ := Normal.forecast f n a b F.above o c e
  obtain ⟨l,k⟩ := (Normal.law F.orbit o t).tide_window c e
  obtain ⟨_,_,y,q⟩ := Normal.locate f n a b F.above l k
  have p := (f.primary_bounds n a b).1
  have v : 3.958 < G.h := (mul_lt_mul_iff_right₀ (by positivity : 0 < 4*π)).mp
    (f.forty_area n a b).1
  norm_num [Band.Holds,Normal.predicted,Forty.peakBand] at y q p
  have m := radial_pos F.inner
  have w := m.trans F.span
  rw [x,sqrt_sq w.le] at r
  have s : 1.989 < F.s :=
    lt_trans ((lt_sqrt (by norm_num : (0:ℝ) ≤ 1.989)).mpr (by linarith only [v])) F.inner
  refine ⟨by linarith only [p],⟨?_,?_⟩,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [le_sqrt (by norm_num) (G.rising _ G.hp.le).le]
    linarith only [p]
  · rw [sqrt_le_iff]; exact ⟨by norm_num,by linarith only [p]⟩
  · have u := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1.989) s
    have z := one_div_lt_one_div_of_lt w r
    rw [width]
    linarith only [u,z]
  · rw [ω,le_sqrt (by norm_num) (G.rising _ (G.hp.trans F.above).le).le]
    linarith only [y]
  · rw [ω,sqrt_le_iff]; exact ⟨by norm_num,by linarith only [y]⟩
  · rw [clock,le_sqrt (by norm_num) (G.intercept_pos F.above).le]
    linarith only [q]
  · rw [clock,sqrt_le_iff]; exact ⟨by norm_num,by linarith only [q]⟩

def Forecast (d : ℝ) :=
  Spacing (F.withMotion d) F.longer ∧ Spacing (F.against d) F.shorter ∧
  (32.77 < F.longer ∧ F.longer < 33.03) ∧ (22.24 < F.shorter ∧ F.shorter < 22.37) ∧
  (∀ k ≥ 1, (30.84 < F.withMotion d k ∧ F.withMotion d k < 33.03) ∧
    (20.97 < F.against d k ∧ F.against d k < 22.37)) ∧
  (∀ k ≥ 3, (32.54 < F.withMotion d k ∧ F.withMotion d k < 33.03) ∧
    (22.09 < F.against d k ∧ F.against d k < 22.37))

theorem forecast (f : Fits P G) (n : G.Dominant)
    (a : Forty.first.mid.Covers (P i)) (b : Forty.second.mid.Covers (P j))
    (o : Normal.Aligned Q)
    (c : Normal.Close (Normal.zero (Full.sample (F.orbit.experiment Q) t)))
    (e : Normal.Close (Normal.shift (Full.sample (F.orbit.experiment Q) t)))
    (h : d ∈ Icc 0 (2*π)) : F.Forecast d := by
  have z := F.range f n a b o c e
  obtain ⟨v,w⟩ := F.delays h
  obtain ⟨r,s⟩ := F.periods z
  exact ⟨v,w,r,s,fun _ => F.early z h,fun _ => F.late z h⟩

theorem from_tables (f : Fits P G) (n : G.Dominant)
    {l : Reading Forty.first.mid} {r : Reading Forty.second.mid}
    (a : l.Matches (P i)) (b : r.Matches (P j))
    (o : Normal.Aligned Q)
    (c : Normal.Close (Normal.zero (Full.sample (F.orbit.experiment Q) t)))
    (e : Normal.Close (Normal.shift (Full.sample (F.orbit.experiment Q) t)))
    (h : d ∈ Icc 0 (2*π)) : F.Forecast d :=
  F.forecast f n (f.covers_record a) (f.covers_record b) o c e h

end
end Theory.EventGeometry.Spherical.Optics.Flash
