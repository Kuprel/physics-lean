import math.WilsonNality

set_option autoImplicit false
open MeasureTheory Filter Topology Theory Theory.WilsonScreening Theory.WilsonVacuum
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonStrongCoupling
open Theory.WilsonTension Theory.SpecialColour

/-! The string tension is a subadditive function of the character of the centre of the gauge group,
in every limit P for which the translation along one axis is ergodic. The end of the file displays
the axioms. -/

namespace Final

/-- **SU(n) on ℤ^(D+3).** Let β > 0, and let P be an infinite-volume limit for which the translation
along the axis 2 is ergodic. If the generator of the centre acts in S as exp(2πik/n), 0 ≤ k ≤ n,
then the string tension of S is at most min(k,n-k) times that of the defining representation. -/
theorem nality_special (D n : ℕ) [NeZero n] {β : ℝ} (hb : 0 < β) :
    letI : Extra := ⟨D⟩
    ∀ P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n), Limit (defining n) (haar n) β P →
      Ergodic (fun (x : (Fin (D+3) → ℤ) × Fin (D+3) → SU n) (e : (Fin (D+3) → ℤ) × Fin (D+3)) =>
        x (e.1 + Pi.single 2 1,e.2)) P →
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour (SU n) I) (k : ℕ),
        k ≤ n → S.ρ (centre n) = Complex.exp (2*Real.pi*Complex.I/n)^k • 1 →
          tension S P ≤ (min k (n-k) : ℕ) * tension (defining n) P := by
  let _ : Extra := ⟨D⟩
  intro P h e I _ _ _ S k hk a
  have hp := h.prob
  exact special_min h hb (clusters_ergodic e) hk a

end Final

#print Clusters
#print Nality
#check @Limit.pair_loops
#check @Limit.split_loops
#check @Limit.split_tension
#check @clusters_ergodic
#check @Limit.clusters_strong
#check @Limit.dual_tension
#check @Limit.fuse_tension
#check @Limit.power_tension
#check @special_nality
#check @special_fuse
#check @special_lower
#check @special_min
#check @special_prime

#print axioms Final.nality_special
#print axioms Limit.pair_loops
#print axioms Limit.split_loops
#print axioms Limit.split_tension
#print axioms clusters_ergodic
#print axioms Limit.clusters_strong
#print axioms Limit.dual_tension
#print axioms Limit.fuse_tension
#print axioms Limit.power_tension
#print axioms special_nality
#print axioms special_fuse
#print axioms special_power
#print axioms special_lower
#print axioms special_min
#print axioms special_prime
