import math.EventExtraDimensions

/-!
# The equality case of the dimension bound

At rank d+2 every column has just two null components and a tangent
component. Normalization by the nonzero comparison with the partner
recovers an exact formula for every signed separation on the resulting
domain. Only the two scalar factors depend on the endpoints separately.
-/

namespace Theory.EventGeometry.Cone.Frame
noncomputable section
open Module Set Filter Topology

variable {E : Type*} {D : Table E} {p : E} (F : Frame D p)
  (h : rank D = dimension D p + 2)

def scale (x : E) := D x F.partner / D p F.partner

@[simp] theorem scale_base : F.scale p = 1 := div_self F.ne

theorem scale_cont (x : E) : Tendsto F.scale (near D x) (𝓝 (F.scale x)) :=
  ((near_iff D).mp tendsto_id F.partner).div_const _

theorem positive : ∀ᶠ x in near D p, 0 < F.scale x :=
  (F.scale_cont p).eventually (lt_mem_nhds (by rw [F.scale_base]; norm_num))

def project : profiles D →ₗ[ℝ] Tangent D p :=
  (LinearMap.snd ℝ ℝ _).comp ((LinearMap.snd ℝ ℝ _).comp (F.equiv h).symm.toLinearMap)

theorem project_extend (z : Extended D p) : F.project h (F.extend z) = z.2.2 := by
  change ((F.equiv h).symm ((F.equiv h) z)).2.2 = _
  rw [LinearEquiv.symm_apply_apply]

@[simp] theorem project_base : F.project h (point D p) = 0 := by
  have a := F.project_extend h (1,0,0)
  simpa [extend_eq] using a

theorem project_lift (v : Tangent D p) : F.project h (F.L v) = v := by
  have a := F.project_extend h (0,0,v)
  simpa [extend_eq,F.adjusted_eq] using a

def position (x : E) : Tangent D p := (F.scale x)⁻¹ • F.project h (point D x)

@[simp] theorem position_base : F.position h p = 0 := by simp [position]

theorem first (x : E) : ((F.equiv h).symm (point D x)).1 = F.scale x := by
  let u := (F.equiv h).symm (point D x)
  have t : F.extend u = point D x := (F.equiv h).apply_symm_apply _
  have a := congrArg (fun z => F.B z F.k) t
  simp only [extend_eq,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    F.ek,F.kk,F.ortho_k] at a
  rw [k,B,map_smul,smul_eq_mul,gram] at a
  change u.1 = D x F.partner / D p F.partner
  rw [div_eq_mul_inv]
  linarith

theorem square (v : Tangent D p) : F.r.pair v v = F.r.square v := by
  rw [pair_eq F.balanced F.finite,isometry F.balanced F.finite]

def ray (v : Tangent D p) : Extended D p := (1,F.r.square v,v)

theorem normalized {x : E} (hx : F.scale x ≠ 0) :
    F.extend (F.ray (F.position h x)) = (F.scale x)⁻¹ • point D x := by
  let z := (F.scale x)⁻¹ • (F.equiv h).symm (point D x)
  have f : z.1 = 1 := by simp [z,F.first,hx]
  have a : F.extend z = (F.scale x)⁻¹ • point D x := by
    unfold z
    rw [map_smul]
    exact congrArg (fun u => (F.scale x)⁻¹ • u) ((F.equiv h).apply_symm_apply _)
  have zero : F.B (F.extend z) (F.extend z) = 0 := by
    rw [a,B,map_smul,map_smul,LinearMap.smul_apply,null]; simp
  rw [F.inner,F.square,f] at zero
  have g : z.2.1 = F.r.square z.2.2 := by linarith
  have e : F.ray (F.position h x) = z := Prod.ext f.symm (Prod.ext g.symm rfl)
  rw [e,a]

theorem ray_pair (v w : Tangent D p) :
    F.B (F.extend (F.ray v)) (F.extend (F.ray w)) = -(F.r.square (v-w))/2 := by
  rw [F.inner,ray,ray]
  simp only [pair_eq F.balanced F.finite,isometry F.balanced F.finite,map_sub,
    LinearMap.sub_apply]
  rw [(symm F.balanced).eq (lift F.balanced F.finite p w) (lift F.balanced F.finite p v)]
  ring

theorem formula {x y : E} (hx : F.scale x ≠ 0) (hy : F.scale y ≠ 0) :
    D x y = F.scale x * F.scale y * F.r.square (F.position h x - F.position h y) := by
  have e := F.ray_pair (F.position h x) (F.position h y)
  rw [F.normalized h hx,F.normalized h hy,B,map_smul,map_smul,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,gram] at e
  field_simp at e
  linarith

end
end Theory.EventGeometry.Cone.Frame
