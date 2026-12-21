import checks.CheckSlabForms

/-!
# A high difference bound on ordinary detector autocorrelations

The moment need not have a sign. Polarization uses the three
reflected autocorrelations of the detector, its reflection about the
middle of the slab, and their difference.
-/
namespace WilsonPublicCheck.SlabReflection
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open SideMirror SlabDifference
variable {g : GaugeGroup} {l : ℕ+} {T n : ℕ} (ν : Measure g.image)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (L : ℕ) (a : C(Configuration g l,ℂ))

def ordinary (i : ℕ) :=
  moment (wilsonLaw g l β ν) (later ((2*i+1)*(2*L)) a) a

theorem polarized (i : ℕ) :
    2*ordinary ν β L a i = radial ν β (2*L) a i +
      radial ν β (2*L) (a.comp (middle L g l)) i -
      radial ν β (2*L) (a - a.comp (middle L g l)) i := by
  let j := a.comp (middle L g l)
  let s := 2*i*(2*L)
  have k : rp ν β j (later s a) = ordinary ν β L a i := by
    rw [ordinary,Nat.succ_mul]
    exact behind ν β a L s
  have t := interchange ν β a j s
  have h : later s (a-j) = later s a - later s j := rfl
  change 2*ordinary ν β L a i = rp ν β a (later s a) + rp ν β j (later s j) -
    rp ν β (a-j) (later s (a-j))
  rw [h]
  unfold rp at *
  rw [sub_left,sub_right,sub_right]
  linarith only [k,t]

theorem ordinary_bound (h : l.val = 2*T) (u : InSlab (2*L) a)
    (r : extent n * (2*L) ≤ T) : |diff (2*n) (ordinary ν β L a) 0| ≤ 6*cost ν β a := by
  have q : 2*L < l.val := by
    have e : 1 ≤ extent n := by unfold extent; omega
    have w : 2*L ≤ T := (Nat.le_mul_of_pos_left _ e).trans r
    rw [h]
    have := half_positive h
    omega
  have j : InSlab (2*L) (a.comp (middle L g l)) := reflects q u
  refine SlabDifference.transfer (polarized ν β L a) (radial_bound ν β _ a h u r) ?_ ?_
  · have w := radial_bound ν β _ _ h j r
    rwa [middle_cost] at w
  have k := cost_sub ν β a (a.comp (middle L g l))
  rw [middle_cost] at k
  exact (radial_bound ν β _ _ h (u.sub j) r).trans (by linarith only [k])

theorem framed_cost (σ : Equiv.Perm Axis) (y : Site l) :
    cost ν β (a.comp (frame σ g y)) = cost ν β a :=
  moment_map (frame σ g y) (show MeasurePreserving (frame σ g y)
    (wilsonLaw g l β ν) (wilsonLaw g l β ν) from
    (links_law σ ν β l).comp (shift_law ν y β)) a a

theorem frame_to_space (σ : Equiv.Perm Axis) (y : Site l) (z : Offset l) {R W : ℕ}
    (e : z.val = sites σ l (jump l R)) (b : OnWalls T (a.comp (frame σ g y)))
    (h : l.val = 2*T) (i : ℕ) :
    ordinary ν β (W*R) a i =
      rp ν β (a.comp (frame σ g y))
        (copiesAt z (a.comp (frame σ g y)) ((2*i+1)*(2*W))) := by
  have k : MeasurePreserving (frame σ g y) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (links_law σ ν β l).comp (shift_law ν y β)
  rw [← wall_rp ν β h b,moved_copies σ y z e,show (2*i+1)*(2*W)*R=(2*i+1)*(2*(W*R)) by ring,
    moment_map _ k]
  rfl

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.ordinary
#print axioms WilsonPublicCheck.SlabReflection.polarized
#print axioms WilsonPublicCheck.SlabReflection.ordinary_bound
#print axioms WilsonPublicCheck.SlabReflection.framed_cost
#print axioms WilsonPublicCheck.SlabReflection.frame_to_space
