import FromAxioms.MetricLightSheets

/-!
# A stationary null pencil in Minkowski space

For a straight ray the construction works for every finite length.
The screen has unit area on the entire interval, independently of the
initial choice of screen axes.
-/

namespace FromAxioms.FlatLightSheet
noncomputable section
open Matrix Curvature RayTransport Rays RayBundle Set Raychaudhuri MetricLightSheets
open LightSheets (ray)

theorem flat_connection : LC flat flat = 0 := by
  funext i
  ext a b
  simp [LC, leviCivita, flat_apply, Derivation.map_algebraMap]

def arc (L : ℝ) (h : 0 ≤ L) : Arc where
  g := flat
  q := flat
  symmetric := by ext i j; rw [transpose_apply, flat_apply, flat_apply, eta_comm]
  inverse := flat_mul_flat
  x := fun t => t • ray
  v := fun _ => ray
  length := L
  generator := by
    refine ⟨h, fun t _ => ?_, fun t _ => ?_⟩
    · simpa using (hasDerivAt_id' t).smul_const ray
    · have hz : connection (LC flat flat) (t • ray) ray = 0 := by
        rw [flat_connection]
        ext i j
        simp [connection, atPoint]
      rw [hz, zero_mulVec, neg_zero]
      exact hasDerivAt_const _ _
  chart := by
    ext i j
    rw [atPoint, Matrix.map_apply, flat_apply, AlgHom.commutes, Algebra.algebraMap_self_apply]
    fin_cases i <;> fin_cases j <;> simp [Forces.eta, Forces.sgn, Horizon.eta]
  light := LightSheets.null_ray
  nonzero := by
    intro he
    have := congrFun he 0
    simp [LightSheets.ray] at this


open scoped Matrix.Norms.Operator

theorem straight {L : ℝ} {h : 0 ≤ L} (e : Extension (arc L h)) :
    e.stop = L ∧ ∀ t ∈ Icc 0 L, e.area t = 1 := by
  let a := arc L h
  have hconst {f : ℝ → Screen} (hf : ∀ t ∈ Icc 0 L, HasDerivAt f 0 t) (u : ℝ)
      (hu : u ∈ Icc 0 L) : f u = f 0 := by
    have hc := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) (C := 0) (fun t ht => (hf t ht).hasDerivWithinAt)
      (by simp) (left_mem_Icc.mpr h) hu
    simpa [sub_eq_zero] using hc
  have hk (t : ℝ) : K a.g (LC a.g a.q) e.path t = 0 := by
    change K flat (LC flat flat) e.path t = 0
    rw [flat_connection]
    ext i j
    have hd (i : Fin 4) : dMat (smoothD 4 i) (0 : Field) = 0 := by ext; simp [dMat_apply]
    simp [K, screenTidal, tidalForm, rm, LightSheets.atEvent, curvature, hd]
  have hv (t : ℝ) (ht : t ∈ Icc 0 L) : V a.g e.path t = 0 := by
    refine (hconst (f := V a.g e.path) ?_ t ht).trans e.initial.2
    intro r hr
    have d : HasDerivAt (V a.g e.path) (-(K a.g (LC a.g a.q) e.path r * J a.g e.path r)) r :=
      (e.deviation hr).law
    rwa [hk, zero_mul, neg_zero] at d
  have ha (t : ℝ) (ht : t ∈ Icc 0 L) : e.area t = 1 := by
    have he : J a.g e.path t = 1 := by
      refine (hconst (f := J a.g e.path) ?_ t ht).trans e.initial.1
      intro r hr
      rw [← hv r hr]
      exact (e.deviation hr).velocity
    exact (congrArg Matrix.det he).trans Matrix.det_one
  exact ⟨e.reaches_end (fun u hu => (ha u (Ico_subset_Icc_self hu)).symm ▸ one_ne_zero), ha⟩

end
end FromAxioms.FlatLightSheet
