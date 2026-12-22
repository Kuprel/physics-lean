import physics.EventNormalLocation

/-!
# A finite-precision prediction from two more probabilities

Use the two reference windows and the log error at the new orbit.
The auxiliary survey in optical implements a change of variables.
No table from that survey appears in any hypothesis.
-/
namespace Theory.EventGeometry.Spherical.Normal
noncomputable section
open Real Set Orbital JacobiEvolution Coupled

theorem angle_bounds {α : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (h : (predicted.optic Forty.matter Forty.peakBand).Holds (sin α ^ 2)) :
    28.49 < degrees α ∧ degrees α < 28.82 := by
  norm_num [Window.optic,predicted,Forty.matter,Forty.peakBand,Band.point,Band.Holds,
    Band.times,Band.plus,Band.ratio,Band.minus] at h
  exact degree_interval (a:=0.22763) (b:=0.23223) p
    ⟨by linarith only [h],by linarith only [h]⟩ (by norm_num)
    (by norm_num [lowTest]) (by norm_num [highTest])

variable {G : Exterior} {x : ℝ}

theorem radius_bounds (u : G.p < x)
    (a : predicted.a.Holds (G.A x)) (b : predicted.q.Holds (G.Q x))
    (k : Forty.matter.Holds (G.D x/x)) :
    8.97 < √x ∧ √x < 9.01 := by
  have p := G.p_pos.trans u
  norm_num [predicted,Forty.matter,Band.Holds] at a b k
  rw [le_div_iff₀ p,div_le_iff₀ p] at k
  have r := G.density_identity x
  have m := mul_le_mul_of_nonneg_left a.1 p.le
  have n := mul_le_mul_of_nonneg_left a.2 p.le
  rw [lt_sqrt (by norm_num),sqrt_lt p.le (by norm_num)]
  constructor <;> linarith only [m,n,b,k,r]

theorem optical (u : G.p < x)
    (a : predicted.a.Holds (G.A x)) (b : predicted.q.Holds (G.Q x))
    (k : Forty.matter.Holds (G.D x/x)) (w : Forty.peakBand.Holds (G.A G.p)) :
    AngularRange (G.Pass x (G.site x u).rider) 28.49 28.82 := by
  obtain ⟨R,f,_,loc,_⟩ := G.survey
  let i : Ioi G.p := ⟨x,u⟩
  have m : predicted.Covers (R i) := by
    rw [Window.Covers,f.slope_eq i,f.intercept_eq,loc]
    exact ⟨a,b⟩
  have h := f.optical_band m (d:=Forty.matter) (by rw [Fits.density,loc]; exact k) w
    (by norm_num [Window.Clear,predicted,Forty.matter,Forty.peakBand,Band.Pos,Band.minus])
  have y := f.observed i
  simp only [Fits.sees,loc] at y
  obtain ⟨z,α,p,s,t⟩ := y
  rw [← s] at h
  exact ⟨z,α,p,t,angle_bounds p h⟩

variable {E : Type*} {P : E → Snapshot} {i j : E} {Q : Mat} {t : ℝ}

theorem forecast (f : Fits P G) (n : G.Dominant)
    (a : Forty.first.mid.Covers (P i)) (b : Forty.second.mid.Covers (P j))
    (u : G.p < x) (o : Aligned Q)
    (c : Close (zero (Full.sample ((G.site x u).experiment Q) t)))
    (e : Close (shift (Full.sample ((G.site x u).experiment Q) t))) :
    |log (target (Full.sample ((G.site x u).experiment Q) t)) - log reserve| ≤ 0.0000022 ∧
    (8.97 < √x ∧ √x < 9.01) ∧
    AngularRange (G.Pass x (G.site x u).rider) 28.49 28.82 := by
  have h := law (G.site x u) o t
  obtain ⟨l,r⟩ := h.tide_window c e
  obtain ⟨v,_,p,q⟩ := locate f n a b u l r
  obtain ⟨w,k,_⟩ := f.primary_bounds n a b
  have y := (G.hp.trans u).le
  have d : Forty.matter.Holds (G.D x/x) :=
    ⟨div_nonneg (n.1.1 x y) (G.hh.trans_le y).le,
      le_trans (G.density_anti n.1 (f.inside i) y v.le) k.2⟩
  exact ⟨h.target_window c e,radius_bounds u p q d,optical u p q d w⟩

theorem from_tables (f : Fits P G) (n : G.Dominant)
    {l : Reading Forty.first.mid} {r : Reading Forty.second.mid}
    (a : l.Matches (P i)) (b : r.Matches (P j))
    (u : G.p < x) (o : Aligned Q)
    (c : Close (zero (Full.sample ((G.site x u).experiment Q) t)))
    (e : Close (shift (Full.sample ((G.site x u).experiment Q) t))) :
    |log (target (Full.sample ((G.site x u).experiment Q) t)) - log reserve| ≤ 0.0000022 ∧
    (8.97 < √x ∧ √x < 9.01) ∧
    AngularRange (G.Pass x (G.site x u).rider) 28.49 28.82 :=
  forecast f n (f.covers_record a) (f.covers_record b) u o c e

end
end Theory.EventGeometry.Spherical.Normal
