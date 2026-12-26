import math.OpticalEvent
import math.MetricVolume

/-!
# The volume density and metric connection for the short-wave expansion
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff

theorem point_onto (x : Pt 4) : ∃ p, point p = x := by
  refine ⟨(x 0,fun i => x i.succ),?_⟩
  rw [point_apply]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  simp

theorem tensor_one (p) : tensor 1 p = 1 := by
  ext i j
  simp only [tensor,of_apply,Matrix.one_apply,number.injective.eq_iff,apply_ite (⇑realize),
    map_zero,map_one]
  split <;> rfl

theorem tensor_det (F : Two) (p) :
    (tensor F p).det = sample (point p) F.det := by
  rw [AlgHom.map_det]
  exact det_submatrix_equiv_self number ((sample (point p)).mapMatrix F)

/-- The two coordinate presentations use the same metric. The connection
and the determinant density will be computed from it. -/
structure Chart where
  frame : Frame
  l : Scalar
  pos : ∀ p, 0 < l p
  g : Two
  q : Two
  symmetric : gᵀ = g
  inv : g * q = 1
  split : ∀ p, tensor g p = spacetime (l p) (frame.Z p)

namespace Chart
variable (C : Chart)

def conn := leviCivita (smoothD 4) C.g C.q

theorem torsion : TorsionFree C.conn := leviCivita_torsion_free _ _ _ C.symmetric
theorem metric : Compatible (smoothD 4) C.conn C.g :=
  leviCivita_compatible _ _ _ C.symmetric C.inv

theorem sym : C.qᵀ = C.q := inverse_symm _ _ C.symmetric C.inv

theorem upper_metric (p) :
    tensor C.q p = inverse (C.l p) (C.frame.Z p) (C.frame.W p) := by
  have e := tensor_mul C.g C.q p
  rw [C.inv,tensor_one,C.split] at e
  exact right_inv_eq_left_inv e.symm
    (mul_eq_one_comm.mp (split_inverse (C.frame.inv p) (C.pos p).ne'))

theorem volume_at (p) :
    Real.sqrt (sample (point p) (-C.g.det)) = densityFactor (spacetime (C.l p) (C.frame.Z p)) := by
  rw [map_neg,← tensor_det,C.split,densityFactor]

theorem neg_det (x : Pt 4) : 0 < sample x (-C.g.det) := by
  obtain ⟨p,rfl⟩ := point_onto x
  rw [← Real.sqrt_pos,C.volume_at,split_volume (C.frame.inv p)]
  have a := nonsingular (C.frame.inv p)
  have b := C.pos p
  positivity

def density : Fn := ⟨fun x => Real.sqrt (sample x (-C.g.det)),
  (smooth_contDiff (-C.g.det)).sqrt (fun x => (C.neg_det x).ne')⟩

theorem density_at (p) :
    realize C.density p = densityFactor (spacetime (C.l p) (C.frame.Z p)) := C.volume_at p

theorem unit_density : IsUnit C.density :=
  local_unit (fun x => (Real.sqrt_pos.mpr (C.neg_det x)).ne')

theorem density_sq : C.density ^ 2 = -C.g.det := by
  apply sample_ext
  intro x
  rw [map_pow]
  exact Real.sq_sqrt (C.neg_det x).le

theorem volume_rate (i) :
    smoothD 4 i C.density = (C.conn i).trace * C.density :=
  MetricDeterminant.rate _ C.inv (C.metric i) C.unit_density (.inr C.density_sq)

end Chart

end
end Theory.WKB
