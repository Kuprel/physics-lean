import math.EventRadialFlight

/-!
# Light signals in the independent radial metric

The physical velocity changes with d. The angular test on the sky
and the two limiting intervals do not. A common flash supplies both
streams at the same moving receiver.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} (U : Factor G) {E L x : ℝ}

def Circular (E L : ℝ) :=
  ∀ t : ℝ, U.NullAt E L (fun s => s*(E/G.F G.p)) (fun _ => √G.p)
    (fun s => s*(L/G.p)) (fun _ => 0) t

theorem circular : U.Circular E L ↔ L^2*G.A G.p = E^2 := by
  constructor
  · intro h
    have g : (0:ℝ)^2 = U.D (√G.p)*(E^2-potential G L (√G.p)) :=
      (U.null_iff (Optics.peak G)).mp (h 0).null
    rw [at_peak] at g
    have m := U.pos _ (Optics.peak G)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (g.symm.trans (by norm_num))).resolve_left m.ne')).symm
  · intro e t
    apply U.assemble (R:=fun _ => √G.p) (V₁:=fun _ => 0) (t:=t) (Optics.peak G) (hasDerivAt_const _ _)
    · simp only [radialRate,at_peak,e,sq_sqrt G.p_pos.le,Exterior.Q,G.photon,sub_self,mul_zero,zero_div,add_zero]
      exact hasDerivAt_const _ _
    · rw [sq_sqrt G.p_pos.le]
      simpa using (hasDerivAt_id' t).mul_const (E/G.F G.p)
    · rw [sq_sqrt G.p_pos.le]
      simpa using (hasDerivAt_id' t).mul_const (L/G.p)
    · rw [at_peak,e,sub_self]
      norm_num

def receives (x : ℝ) (O : Observer) (d : Sky) :=
  let E := energy G x O d
  let L := angularMomentum x O d
  0 ≤ d.x ∧ (U.Passage E L (√G.h) ∨ (U.Circular E L ∧ U.Passage E L (√G.p)))

theorem threshold (h : G.p < x) (O : Observer) :
    G.Pass x O = U.receives x O := by
  funext d
  apply propext
  have y := G.p_pos.trans h
  have z : 0 < G.F x := (G.site x h).lapse_pos
  have p : 0 < energy G x O d := mul_pos (sqrt_pos.mpr z) (O.future d)
  have e : energy G x O d ^ 2 = G.F x * O.T d ^ 2 := by rw [energy,mul_pow,sq_sqrt z.le]
  have l : angularMomentum x O d ^ 2 = x*(d.h^2+(O.Y d)^2) :=
    sq_sqrt (by positivity)
  rw [G.pass_iff h,← e,← l]
  simp only [receives,U.passes,U.circular]
  apply and_congr_right
  intro _
  constructor
  · intro k
    exact k.lt_or_eq.imp_right fun w => ⟨w,U.passage (edge_clear p w)⟩
  · rintro (k|⟨k,_⟩)
    · exact k.le
    · exact k.le

variable (F : Flash G)

theorem silhouette (h : U.small F) :
    Cap (U.receives F.x (U.site F h).rider) F.shadow := by
  rw [← U.threshold F.above,U.rider]
  exact F.silhouette

def position (δ t : ℝ) := δ+F.ω*(t-U.duration F 0)

theorem both {δ : ℝ} (a : 0 ≤ δ) (b : δ ≤ 2*π) (n : ℕ) :
    U.Flight F.s F.o ((U.co F).impact (lap δ n)) ((U.co F).arrival (lap δ n))
      (U.position F δ ((U.co F).arrival (lap δ n)) + 2*π*n) ∧
    U.Flight F.s F.o (-(U.counter F).impact (lap (2*π-δ) n)) ((U.counter F).arrival (lap (2*π-δ) n))
      (U.position F δ ((U.counter F).arrival (lap (2*π-δ) n)) - 2*π*(n+1 : ℝ)) := by
  have c := U.hit F (U.co F) rfl (lap_nonneg a n) (σ:=1) (by norm_num)
  have d := U.hit F (U.counter F) rfl (lap_nonneg (sub_nonneg.mpr b) n) (σ:=-1) (by norm_num)
  simp only [one_mul] at c
  simp only [neg_one_mul] at d
  have z : (U.co F).arrival 0 = U.duration F 0 := by rw [Receiver.arrival,Receiver.impact_zero]; rfl
  have w : (U.counter F).arrival 0 = U.duration F 0 := by
    rw [Receiver.arrival,Receiver.impact_zero]; rfl
  rw [z,show (U.co F).Ω = F.ω from rfl] at c
  rw [w,show (U.counter F).Ω = -F.ω from rfl] at d
  unfold position
  constructor
  · rw [show δ + F.ω*((U.co F).arrival (lap δ n)-U.duration F 0) + 2*π*n =
        lap δ n + F.ω*((U.co F).arrival (lap δ n)-U.duration F 0) by unfold lap; ring]
    exact c
  · rw [show δ + F.ω*((U.counter F).arrival (lap (2*π-δ) n)-U.duration F 0) - 2*π*(n+1 : ℝ) =
        -lap (2*π-δ) n + - -F.ω*((U.counter F).arrival (lap (2*π-δ) n)-U.duration F 0) by
          unfold lap; ring]
    exact d

end
end Theory.EventGeometry.Spherical.Radial.Factor
