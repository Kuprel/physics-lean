import checks.CheckLoopGramWilson
import checks.CheckLoopPositive
import math.LoopReadings

/-!
# Multiscale force comparison for matched Wilson boxes

The surface used in the analytic estimates is the logarithm of the
actual mean fundamental trace. Every sub-period row and column has
the required positivity properties. No statement about the limit
of the force is assumed.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open LoopBounds StepIntervals PerturbativeMatching Reflected UnsolvedTargets.Infrared
attribute [local instance] Mirror.periodic_prob

theorem wilson_surface {g : GaugeGroup} {l : ℕ+} {i : Axis} {T : ℕ}
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
    (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis)
    (u : ∀ r j, r < l.val → j < l.val → 0 < W ν β l i r j) :
    Surface (l.val-1) (fun r j => Real.log (W ν β l i r j)) := by
  constructor
  · intro j e
    exact (hankel_width ν β j h t q s).regular (across_base ν β h t q s j)
      (fun r v => u r j (by omega) (by omega))
  intro r e
  exact (loop_hankel ν β r h t q s).regular (along ν β h t q s r)
    (fun j v => u r j (by omega) (by omega))

variable {G : WilsonPublicCheck.Volume.Group} (M : WilsonPublicCheck.Volume.Run G) (i : Axis)

def frame (R T v n : ℕ) : LoopBounds.Frame where
  f r j := Real.log ((table M i).W v n r j)
  L := (M.1.family.period v * M.1.family.denominator n).val - 1
  d := (table M i).denominator n
  x := R * (table M i).denominator n
  y := T * (table M i).denominator n

theorem validity (s : i < timeAxis) :
    ∀ᶠ n in atTop, ∀ v R T, (frame M i R T v n).valid := by
  have := M.1.family.probability
  have := M.1.family.invariantHaar
  filter_upwards [all_positive M i s,cold M 0] with n p b
  intro v R T
  let C := M.1.family
  let l := C.period v * C.denominator n
  have h := even_period M.2.trajectory n v
  have z : 4 ∣ l.val := dvd_mul_of_dvd_left (M.2.trajectory.periodFour v) _
  have w : 4 ≤ l.val := Nat.le_of_dvd l.pos z
  have m : 2 ≤ half C n v := by
    change l.val = 2*half C n v at h
    omega
  exact wilson_surface C.haar (C.beta n v) h m (b v).le s.ne (p v)

theorem fine_eq {R T v n : ℕ} (p : (table M i).positive R T v n) :
    (frame M i R T v n).fine = (table M i).force R T v n := by
  have e := Theory.Creutz.log_cell (s:=1) (p 0 0 (by decide) (by decide))
    (p 1 0 (by decide) (by decide)) (p 0 1 (by decide) (by decide))
    (p 1 1 (by decide) (by decide))
  simp only [Nat.add_zero] at e
  change _ = _ * Theory.Creutz.ratio _ _ _ 1
  simp only [Nat.add_zero,e]
  simp only [LoopBounds.Frame.fine,frame,mixed,secant,Nat.add_zero,Nat.sub_zero,
    Nat.cast_zero,mul_zero,zero_add,div_one,Theory.Creutz.delta]
  ring

theorem force_estimate (s : i < timeAxis) (R T : ℕ) :
    ∀ᶠ v in atTop, ∀ᶠ n in atTop, ∀ (z : LoopBounds.Size) (A B : ℝ) (j : ℕ),
      Allows (frame M i R T v n) z B → 0 ≤ B → (frame M i R T v n).factor z ≤ A → 0 < j →
      |(frame M i R T v n).sample z j - (table M i).force R T v n| ≤
        48*Real.exp (28*B)*A/(j:ℝ) := by
  filter_upwards [four_corners M i s R T] with v u
  filter_upwards [validity M i s,u] with n a p
  intro z A B j e b w h
  rw [← fine_eq M i p]
  exact LoopBounds.Frame.approx (a v R T) e b w h

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.wilson_surface
#print axioms WilsonPublicCheck.Creutz.frame
#print axioms WilsonPublicCheck.Creutz.validity
#print axioms WilsonPublicCheck.Creutz.fine_eq
#print axioms WilsonPublicCheck.Creutz.force_estimate
