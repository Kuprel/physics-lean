import math.EventRadialFinite
import math.EventHaloSurvey

/-!
# Finite windings at an orbit omitted from the clock survey

The numerical predictions use three inferred coefficients at
squared radius 400. The winding threshold
depends on the source and receiver only through their difference
in reciprocal radius.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {I : Type*} {G : Exterior} {U : Factor G} {F : Flash G}

def benchmark (P : I → Snapshot) :=
  extend P slope 400 = 401/1024000 ∧
  extend P intercept 400 = 1200*(401/1024000) ∧ weight P 400 = 10*(401/1024000)

structure Target (U : Factor G) (F : Flash G) : Prop where
  energy : U.Dominant
  receiver : F.o = 20
  scale : U.D F.o * G.A F.x = 401/1024000
  peak : G.A G.p = 10*G.A F.x
  tide : F.orbit.vertical = 1/1200

theorem Survey.target {P : I → Snapshot} (f : Survey P U) (m : Isolated U) (k : benchmark P)
    (x : F.x = 400) : Target U F := by
  have r : F.o = 20 := by
    have y := radial_pos (F.inner.trans F.span)
    rw [Flash.x] at x
    nlinarith only [x,y]
  obtain ⟨a,q⟩ := f.derivatives m F.above.le
  have j := f.scale_at m F.above.le
  have p := sqrt_sq (radial_pos (F.inner.trans F.span)).le
  unfold benchmark at k
  rw [← x,a,q,j,show √F.x = F.o from p] at k
  have h := U.at_receiver F
  obtain ⟨u,v,z⟩ := k
  refine ⟨m.energy,r,u,?_,?_⟩
  · apply mul_left_cancel₀ h.ne'
    linarith only [u,z]
  · rw [Flash.orbit,Site.vertical,G.site_q]
    change G.A F.x / G.Q F.x = _
    rw [← mul_div_mul_left _ _ h.ne',u,v]
    norm_num

namespace Target
variable (h : Target U F)
include h

theorem phase {C : Receiver G} (w : C.bend = U.bend F) {d : ℝ}
    (a : -F.ω ≤ C.Ω) (b : 18.849*F.width ≤ 7/60*d) :
    3.16*F.ω < C.Ω + 2*π/C.interval d ∧ C.Ω + 2*π/C.interval d < 3.19*F.ω := by
  have k := F.omega_pos
  have p : 0 < d := by linarith only [b,F.width_pos]
  have e : F.ω^2 = G.A F.x := sq_sqrt (G.rising _ (G.hp.trans F.above).le).le
  have l : 3.16*F.ω < √(G.A G.p) := by
    rw [lt_sqrt (by positivity)]
    nlinarith only [h.peak,e,sq_pos_of_pos k]
  have v := l.trans (C.inverse_interval p).1
  have t := U.width_error h.energy F C w (K:=4/3) (by norm_num)
    (by linarith only [a,l,k]) p
  have y : (4/3*F.width)^2/d^2 ≤ (4/3*(7/60)/18.849)^2 := by
    rw [← div_pow]
    apply pow_le_pow_left₀ (div_nonneg (by have := F.width_pos; positivity) p.le)
    rw [div_le_div_iff₀ p (by norm_num)]
    linarith only [b]
  refine ⟨v,?_⟩
  rw [← sq_lt_sq₀ (by linarith only [k,v]) (by positivity)]
  apply (mul_lt_mul_iff_right₀ (U.at_receiver F)).mp
  rw [h.peak] at t
  rw [mul_pow,e]
  linarith only [t,y,h.scale]

theorem windows {δ : ℝ} {j : ℕ} (p : δ ∈ Icc 0 (2*π)) (b : (180/7:ℝ)*F.width ≤ j) :
    let v := √F.orbit.vertical
    2.86 < v * U.withMotion F δ j ∧ v * U.withMotion F δ j < 3 ∧
    1.499 < v * U.against F δ j ∧ v * U.against F δ j < 1.55 := by
  have l (s : ℝ) (q : 0 ≤ s) : 18.849*F.width ≤ 7/60*lap s j := by
    unfold lap
    linarith only [q,b,mul_le_mul_of_nonneg_right pi_gt_d4.le (Nat.cast_nonneg (α:=ℝ) j)]
  have z := h.phase (C:=U.co F) rfl (by change -F.ω ≤ F.ω; linarith only [F.omega_pos]) (l δ p.1)
  have y := h.phase (C:=U.counter F) rfl (le_refl (-F.ω)) (l _ (sub_nonneg.mpr p.2))
  have g : √F.orbit.vertical * F.clock = F.ω := by
    rw [Flash.orbit,Site.vertical,G.site_q,sqrt_div (G.site F.x F.above).ha.le]
    exact div_mul_cancel₀ _ F.clock_pos.ne'
  have u := (U.co F).interval_pos (lap_nonneg p.1 j)
  have v := (U.counter F).interval_pos (lap_nonneg (sub_nonneg.mpr p.2) j)
  rw [show (U.co F).Ω = F.ω from rfl] at z
  rw [show (U.counter F).Ω = -F.ω from rfl] at y
  have e (x w t : ℝ) (k : 0 < t) (a : 3.16*x < w+2*π/t ∧ w+2*π/t < 3.19*x) :
      (3.16*x-w)*t < 2*π ∧ 2*π < (3.19*x-w)*t :=
    ⟨(lt_div_iff₀ k).mp (by linarith only [a.1]),(div_lt_iff₀ k).mp (by linarith only [a.2])⟩
  have a₁ := e _ _ _ u z
  have a₂ := e _ _ _ v y
  dsimp only
  rw [Factor.withMotion,Factor.against,Receiver.gap_eq,Receiver.gap_eq,← mul_assoc,g,← mul_assoc,g]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a₁.1,a₁.2,a₂.1,a₂.2,pi_gt_d4,pi_lt_d4]

end Target
end
end Theory.EventGeometry.Spherical.Radial.Clocks
