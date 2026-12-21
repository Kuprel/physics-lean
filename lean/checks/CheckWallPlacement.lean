import checks.CheckWallScaleTest
import checks.CheckWallObservations

/-!
# Keeping all detectors on the same Wilson walls

Translate a slab in its longitudinal direction and rescale
the observable. Its support and quadratic cost remain explicit.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences

variable {g : GaugeGroup} {l : ℕ+} {T W K N : ℕ} {a f : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {ε : ℝ}

variable {w R : ℕ} (σ : Equiv.Perm Axis) (y : Site l)

theorem copies_chain (a : C(Configuration g l,ℂ)) (i j : ℕ) :
    copiesAt z (copiesAt z a i) j = copiesAt z a (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun X => moved X z) ih

theorem place (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (i : ℕ) (r : ℝ) :
    ∃ x, Reads (patch σ x (w*R) T) (r • a) ∧
      a.comp (frame σ g x) = copiesAt z (a.comp (frame σ g y)) i := by
  let x := y + sites σ l (jump l (i*R))
  have d : a.comp (frame σ g x) = copiesAt z (a.comp (frame σ g y)) i := by
    rw [moved_copies σ y z e]
    exact ContinuousMap.ext fun U => congrArg a (slide_frame σ y _ U).symm
  obtain ⟨p,v⟩ := (patch_mem σ y).mp u
  have wall : OnWalls T (a.comp (frame σ g x)) := d.symm ▸ copies_wall z v _
  refine ⟨x,(patch_mem σ x).mpr ⟨in_scale p r,?_⟩,d⟩
  exact fun U V k => congrArg (r • ·) (wall U V k)

theorem contrast_at (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (f : C(Configuration g l,ℂ)) (r : ℝ) :
    let D := a.comp (frame σ g y)
    changeScore σ y ν β (w*R) (gradient f z) (r • a) =
      2*r * cross (observe ν β z f D) 1 (2*w) 0 - r^2*rp ν β D D := by
  intro D
  have v := ((patch_mem σ y).mp u).2
  have q := neighbor_contrast σ y ν β (f:=gradient f z) (w:=w) h z e v 0 r
  rw [cross,rise_reading,rise_reading]
  simpa only [zero_mul,zero_add,one_mul,D,show jump l 0 = 0 by simp [jump],
    show sites σ l 0 = 0 by rfl,add_zero] using q

theorem contrast_place (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (f : C(Configuration g l,ℂ)) (i : ℕ) (r : ℝ) :
    let D := a.comp (frame σ g y)
    ∃ x, Reads (patch σ x (w*R) T) (r • a) ∧
      changeScore σ x ν β (w*R) (gradient f z) (r • a) =
        2*r * cross (observe ν β z f D) 1 (2*w) i - r^2*rp ν β D D := by
  intro D
  obtain ⟨x,p,d⟩ := place z σ y e u i r
  have v : Reads (patch σ x (w*R) T) a := (patch_mem σ x).mpr
    ⟨((patch_mem σ y).mp u).1,d.symm ▸ copies_wall z ((patch_mem σ y).mp u).2 _⟩
  refine ⟨x,p,?_⟩
  rw [contrast_at ν β z σ x h e v f r,d,copies_square]
  simp only [cross,rise_reading,copies_chain,Nat.zero_add,Nat.add_zero,D]

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.copies_chain
#print axioms WilsonPublicCheck.SideMirror.place
#print axioms WilsonPublicCheck.SideMirror.contrast_at
#print axioms WilsonPublicCheck.SideMirror.contrast_place
