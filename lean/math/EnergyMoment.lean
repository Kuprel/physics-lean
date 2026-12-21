import math.EnergyFlux

/-!
# The sixth moment identity for two times

Only the difference of the uncentered readings is used. Positive
Gaussian width stays arbitrary throughout this identity.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

structure Admissible (A : Data) : Prop where
  power : Sixth A
  cont : ∀ t, 0 < t → Continuous (A.response t)
  drops : ∀ h, 0 ≤ h → Tests (fun t r => A.response t r - A.response (t+h) r)

theorem Admissible.diff_cont (d : Admissible A) {h : ℝ} (e : 0 ≤ h)
    (t : ℝ) (p : 0 < t) : Continuous (fun r => A.response t r - A.response (t+h) r) :=
  (d.cont t p).sub (d.cont _ (add_pos_of_pos_of_nonneg p e))

theorem Admissible.sixth_drop (d : Admissible A) (p : 0 < t) (q : 0 < a) {h : ℝ} (e : 0 ≤ h) :
    moment6 A a t - moment6 A a (t+h) =
      15/(4*a^2)*probe a (fun r => A.response t r - A.response (t+h) r) := by
  have v := add_pos_of_pos_of_nonneg p e
  have m := probe_finite q (d.diff_cont e t p) ((d.drops h e).nonneg p)
  have u := (sixth_finite d.power p q).integrableOn (s:=Ioi 0)
  have z := (sixth_finite d.power v q).integrableOn (s:=Ioi 0)
  have b := (bracket_zero d.power p q).sub (bracket_zero d.power v q)
  rw [sub_zero] at b
  have uz : IntegrableOn (fun r => sixthTerm A a t r - sixthTerm A a (t+h) r) (Ioi 0) := u.sub z
  have r := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0)
    (fun y _ => bracket_drop A p v a y) ((m.const_mul 15).sub (uz.const_mul (4*a^2))) b
  rw [integral_sub (m.const_mul 15) (uz.const_mul (4*a^2)),
    integral_const_mul,integral_const_mul,integral_sub u z] at r
  have w (s : ℝ) : bracket A a s 0 = 0 := by simp [bracket,Data.flux,Data.mass]
  rw [w,w] at r
  unfold moment6 probe
  field_simp
  linarith only [r]

theorem Admissible.positive (d : Admissible A) (q : 0 < a) {h : ℝ} (e : 0 < h) :
    LaplaceTests.Positive (fun t => (moment6 A a t - moment6 A a (t+h))/h) := by
  refine (((d.drops h e.le).probe_positive (d.diff_cont e.le) q).scale
    (show 0 ≤ 15/(4*a^2)/h by positivity)).congr ?_
  intro t p
  rw [d.sixth_drop p q e.le]
  ring

end
end Theory.RadialEnergy
