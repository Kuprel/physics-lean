import math.ModularSupport
import math.StripMatrix

/-!
# Locality of the relative modular cocycle

Two graph resolvents yield the same weak averages as the product
of two relative unitary groups. Separating the averages proves both
membership in the algebra and independence of the common vector.

This uses the resolvent method of A. van Daele. Spectral packets let
us apply the second resolvent without introducing a modular conjugation.
-/
namespace Theory.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

open CutEntropy (UnitaryOp)

/-- Change the second vector of a relative modular operator. -/
def change (M : VonNeumannAlgebra H) (a b c : H) (t : ℝ) : UnitaryOp H :=
  ((flow M a b).U (-t)).trans ((flow M a c).U t)

theorem action (M : VonNeumannAlgebra H) (a b c : H) (t : ℝ) (x : H) :
    change M a b c t x = (flow M a c).U t ((flow M a b).U (-t) x) := rfl

theorem strong (M : VonNeumannAlgebra H) (a b c x : H) :
    Continuous (fun t => change M a b c t x) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_dist_tendsto_zero.mpr ?_
  let y := change M a b c t x
  have e (s : ℝ) : dist (change M a b c s x) y =
      dist ((flow M a b).U (-s) x) ((flow M a c).U (-s) y) := by
    rw [← ((flow M a c).U (-s)).isometry.dist_eq (change M a b c s x),action,
      ← Stone.Flow.add,neg_add_cancel,Stone.Flow.zero]
  have p : Continuous (fun s => dist (change M a b c s x) y) := by
    simp_rw [e]
    exact ((flow M a b).strong x |>.comp continuous_id'.neg).dist
      ((flow M a c).strong y |>.comp continuous_id'.neg)
  simpa only [y,dist_self] using p.tendsto t

variable {θ φ : ℝ}

theorem corner_eq (h : Double M b c (scale φ) (scale θ) 1 X) (ha : Standard M a)
    (p : Packet M a b u) (r : Packet M a c v) (t : ℝ) :
    StripIntegral.matrix (change M a b c) u v t =
      edges (scale φ) (edges (scale θ) (fun z =>
        ⟪v,r.oper z (X (p.oper (-z) u))⟫_ℂ)) (axis t) := by
  have e := h.2 a ha _ _ _ _ _ _ (p.step (-(axis t))) (r.step (-(axis t)))
  rw [one_apply_eq_self] at e
  rw [StripIntegral.matrix,action,Stone.move,← p.time,← r.time,show axis (-t) = -axis t by
    simp [axis],e,corners]
  simp only [Packet.form]
  simp only [map_add,map_one,map_neg,show conj (axis t) = -axis t by simp [axis],
    neg_add,neg_neg]

theorem full_orbit (hb : Standard M b) (x : H) : x ∈ orbitSpace M b := by
  have q := CyclicIsometry.full (orbit_total hb.there) (orbit_closed M b)
    (fun Y => orbit_mem b Y.property)
  rw [q]
  exact mem_top

theorem acts_of_commute {U : UnitaryOp H}
    (h : ∀ Y ∈ M.commutant, ∀ x, Y (U x) = U (Y x)) : actsIn U M := by
  suffices p : actsIn U M.commutant.commutant by
    rwa [VonNeumannAlgebra.commutant_commutant] at p
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hy =>
    ContinuousLinearMap.ext (h Y hy)

end
end Theory.RelativeGraph.Resolvent
