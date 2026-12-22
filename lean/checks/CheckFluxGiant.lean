import math.FluxOrbit

/-! # Fixed inputs and a third height on both sides of the comparison -/
namespace FluxGiantChecks
noncomputable section
set_option autoImplicit false
open Theory.Giant Theory.Giant.Sea Theory.Giant.Comparison Theory.Droplet Filter Topology

def half := chargeAt (1/2)

theorem feasible :
    ∀ᶠ N in atTop, (∃ θ, Orbit N (half N) θ) ∧
      Flux.Circular (Flux.cell N) ((half N:ℝ)/N) (Flux.giant N (half N)) :=
  realized (by norm_num : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1)

def Agrees (Y Z r : ℝ) : Prop :=
  Tendsto (fun N => matrixRatio N (half N) 2 Y Z) atTop (𝓝 r) ∧
  ∀ D : ℕ → ℂ → ℝ, (∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((half N:ℝ)/N) (D N)) →
    Tendsto (fun N => Flux.quotient (D N) N 2 Y Z) atTop (𝓝 r)

theorem half_limit {Y Z : ℝ} (hy : 0 < Y) (hz : 0 < Z) :
    Agrees Y Z (ratioAt 2 (1/2) Y Z) :=
  (ratios (.of_forall (charge_bound (by norm_num : (1/2:ℝ) ≤ 1)))
    (charge_limit (by norm_num : (0:ℝ) ≤ 1/2)) (by norm_num) le_rfl hy hz).2

theorem first_pair : Agrees 1 2 (81/256) := by
  convert half_limit (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2) using 1
  norm_num [ratioAt,Sea.fraction]

theorem third_height : Agrees 1 3 ((19/27)^4) := by
  convert half_limit (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 3) using 1
  norm_num [ratioAt,Sea.fraction]

theorem predict {a : ℝ} (ha : a ≤ 1) (h : ratioAt 2 a 1 2 = 81/256) :
    ratioAt 2 a 1 3 = (19/27)^4 := by
  have t : ratioAt 2 a 1 2 = ratioAt 2 (1/2) 1 2 := by rw [h]; norm_num [ratioAt,Sea.fraction]
  rw [(distinguish_ratio 2 ha (by norm_num) (by norm_num) (by norm_num)).mp t]
  norm_num [ratioAt,Sea.fraction]

#print axioms Flux.circular_iff
#print axioms Flux.Circular.binary
#print axioms Flux.Circular.field
#print axioms Flux.Angular.puncture
#print axioms Flux.quotient_limit
#print axioms matrixScan_eq
#print axioms signed_match
#print axioms ratios
#print axioms common_size
#print axioms feasible
#print axioms first_pair
#print axioms third_height
#print axioms predict

end
end FluxGiantChecks
