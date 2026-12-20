import math.EventShadowTolerance

/-!
# Exact identifiability without uniform precision at launch

Two circular orbits give arbitrarily close full probability records
near preparation, even at endpoints passing both rank tests. Their
predicted squared angular sines differ by 2/7.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Weyl Weyl.Model Filter Set Topology
open scoped Matrix.Norms.Operator InnerProductSpace

variable {m : ℕ} [NeZero m] (F G : Tidal m) {ε : ℝ}

def joint (z w : Phase m) (t : ℝ) :=
  let W := (system (Axis m)).W
  ‖⟪F.propagator 0 t (W z (packet m)),W w (F.propagator 0 t (packet m))⟫_ℂ‖^2

theorem joint_cont (z w : Phase m) : Continuous (joint F z w) := by
  let W := (system (Axis m)).W
  have u (v : Packet m) : Continuous (fun t => F.propagator 0 t v) :=
    (F.implements.continuous v).comp
      (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => ((0:ℝ),t)))
  exact ((u (W z (packet m))).inner ((W w).continuous.comp (u (packet m)))).norm.pow 2

theorem joint_zero (z w : Phase m) : joint F z w 0 = joint G z w 0 := by
  have e (H : Tidal m) (v : Packet m) : H.propagator 0 0 v = v :=
    (H.propagator 0 0).injective (H.implements.compose 0 0 0 v)
  simp only [joint,e]

theorem near (h : 0 < ε) (z w : Phase m) :
    ∀ᶠ t in 𝓝 (0:ℝ), Within 0 ε (joint F z w t) (joint G z w t) := by
  have a := ((joint_cont F z w).sub (joint_cont G z w)).abs
  have k : |joint F z w 0 - joint G z w 0| < ε := by rw [joint_zero F G,sub_self,abs_zero]; exact h
  filter_upwards [(a.tendsto 0).eventually_lt_const k] with t ht
  exact ⟨sq_nonneg _,sq_nonneg _,ht.le⟩

theorem close_launch (h : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), Tolerance 0 ε (sample F t) (sample G t) := by
  have b (w : Fin m → Phase m) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i,
      Within 0 ε (joint F 0 (w i) t) (joint G 0 (w i) t) ∧
      ∀ j : Fin m, Within 0 ε (joint F (point (unitAxis j) 0) (w i) t)
        (joint G (point (unitAxis j) 0) (w i) t) ∧
        Within 0 ε (joint F (point 0 (unitAxis j)) (w i) t)
        (joint G (point 0 (unitAxis j)) (w i) t) :=
    eventually_all.mpr fun i => (near F G h _ _).and
      (eventually_all.mpr fun j => (near F G h _ _).and (near F G h _ _))
  filter_upwards [b (fun i => point 0 (unitAxis i)),b shift] with t k l
  exact ⟨⟨fun i => (k i).1,fun i j => ((k i).2 j).1,fun i j => ((k i).2 j).2⟩,
    ⟨fun i => (l i).1,fun i j => ((l i).2 j).1,fun i j => ((l i).2 j).2⟩⟩

end
end Theory.JacobiEvolution.Coupled.Full

namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix Real Filter Set Topology JacobiEvolution.Coupled

def innerOrbit : Circle := ⟨1,6,by norm_num,by norm_num⟩
def outerOrbit : Circle := ⟨1,12,by norm_num,by norm_num⟩

theorem two_orbits :
    sin (innerOrbit.radius innerOrbit.rider)^2 = 3/7 ∧
    sin (outerOrbit.radius outerOrbit.rider)^2 = 1/7 := by
  rw [Circle.rider_radius,Circle.rider_radius]
  norm_num [Circle.z,Circle.u,innerOrbit,outerOrbit]

theorem no_uniform_precision {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ p q : Snapshot,
      Observed p innerOrbit t ∧ Observed q outerOrbit t ∧ Check p ∧ Check q ∧
      Full.Tolerance 0 ε p q ∧
      sin (orbitAngle p)^2 - sin (orbitAngle q)^2 = 2/7 := by
  have o : (1 : Mat) * (1 : Mat)ᵀ = 1 := by simp
  filter_upwards [usable innerOrbit 1 o,usable outerOrbit 1 o,
    (Full.close_launch (innerOrbit.experiment 1) (outerOrbit.experiment 1) h).filter_mono
    nhdsWithin_le_nhds] with t a b e
  obtain ⟨g,p,_,u⟩ := a
  obtain ⟨k,q,_,v⟩ := b
  refine ⟨_,_,p,q,(check_iff _).mpr ⟨g,_,_,p⟩,(check_iff _).mpr ⟨k,_,_,q⟩,e,?_⟩
  rw [u,v,two_orbits.1,two_orbits.2]
  norm_num

end
end Theory.EventGeometry.Orbital
