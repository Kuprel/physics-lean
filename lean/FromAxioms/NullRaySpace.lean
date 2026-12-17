import FromAxioms.NullScalarProbe

/-!
# Localized scalar smearings

The real rapidity packet paired with any real transverse wave belongs
to the closed wedge subspace. First test the two strip edges against
Schwartz functions. Then pass to an arbitrary transverse indicator in
the one-particle norm.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

open LightFrontShell ModularStrip

theorem tensor_cont (r : Longitudinal) : Continuous (tensor (Y:=Plane) r) := by
  suffices LipschitzWith ‖r‖₊ (tensor (Y:=Plane) r) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have e : tensor r (x-y) = tensor r x - tensor r y := by
    apply tensor_inner_ext
    intro f g
    rw [inner_sub_right,tensor_inner,tensor_inner,tensor_inner,inner_sub_right,mul_sub]
  rw [dist_eq_norm,dist_eq_norm,← e,coe_nnnorm]
  apply le_of_eq
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := tensor_inner r r (x-y) (x-y)
  simp only [inner_self_eq_norm_sq_to_K] at h
  rw [mul_pow]
  exact_mod_cast h

theorem smooth_mem (a : ℝ) (n : ℕ) (g : 𝓢(Plane,ℂ)) :
    tensor (ray a n) (g.toLp 2 volume + star (g.toLp 2 volume)) ∈ base := by
  let b : K := g.toLp 2 volume + star (g.toLp 2 volume)
  let v : One := tensor (ray a n) b
  let F := fun (p : Parameters) (z : ℂ) =>
    gaussian n (continued a p.1 z) * (g p.2 + conj (g p.2))
  have ev : ⇑v =ᵐ[volume] fun p =>
      gaussian n ((p.1:ℂ)+a) * (g p.2 + conj (g p.2)) := by
    filter_upwards [tensor_ae (ray a n) b,first_ae (Y:=Plane) (ray_ae a n),
      second_ae (X:=ℝ) (Lp.coeFn_add (g.toLp 2 volume) (star (g.toLp 2 volume))),
      second_ae (X:=ℝ) (star_ae (g.toLp 2 volume)),second_ae (X:=ℝ) (g.coeFn_toLp 2 volume)]
      with p e r h k i
    change tensor (ray a n) _ p = _
    rw [e,r,show b p.2 = _ from h,Pi.add_apply,k,i]
  rw [position_condition]
  intro y
  change Boundary (fun t => ⟪y,U t v⟫_ℂ) (fun t => ⟪y,U t (star v)⟫_ℂ)
  let A := (SchwartzMap.seminorm ℝ 0 0) g
  refine weak (b:=‖v‖) (c:=‖star v‖) (fun _ => (LinearIsometry.norm_map _ _).le)
    (fun _ => (LinearIsometry.norm_map _ _).le) F ?_ ?_ (Real.exp ((π/4)^2) * (A+A))
    ?_ ?_ ?_ y
  · have := g.continuous
    unfold Function.uncurry F gaussian continued
    fun_prop
  · intro p
    unfold F gaussian continued
    fun_prop
  · intro p z hz
    unfold F
    rw [norm_mul]
    have h : ‖g p.2‖ ≤ A := g.norm_le_seminorm ℝ _
    exact mul_le_mul (continued_bound n a p.1 hz)
      ((norm_add_le _ _).trans (add_le_add h (by rwa [norm_conj])))
      (norm_nonneg _) (Real.exp_pos _).le
  · intro t
    filter_upwards [U_ae t v,(shift_preserve t).quasiMeasurePreserving.ae ev] with p h k
    rw [h,k]
    exact congrArg (· * (g p.2 + conj (g p.2))) (continued_left n a p.1 t).symm
  intro t
  filter_upwards [U_ae t (star v),(shift_preserve t).quasiMeasurePreserving.ae (star_ae v),
    (shift_preserve t).quasiMeasurePreserving.ae ev] with p h k j
  rw [h,k,j,map_mul,map_add,starRingEnd_self_apply,add_comm (conj (g (shift t p).2))]
  exact congrArg (· * (g p.2 + conj (g p.2))) (continued_right n a p.1 t).symm

theorem real_mem (a : ℝ) (n : ℕ) (g : K) (hg : star g = g) :
    tensor (ray a n) g ∈ base := by
  have h : closure (range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane))) ⊆
      {v : K | tensor (ray a n) (v + star v) ∈ base} := by
    apply closure_minimal _ (base_closed.preimage
      ((tensor_cont (ray a n)).comp (continuous_id.add star_cont)))
    rintro _ ⟨f,rfl⟩
    exact smooth_mem a n f
  have t : tensor (ray a n) (g + star g) ∈ base :=
    h (SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) g)
  rw [hg,tensor_snd_add,← two_smul ℝ] at t
  simpa using base.smul_mem ((2:ℝ)⁻¹) t

theorem ray_mem (a : ℝ) (n : ℕ) (z : ℂ) :
    tensor (ray a n) (transverse z n) ∈ base := by
  apply real_mem
  apply Lp.ext
  filter_upwards [star_ae (transverse z n),transverse_ae z n] with p h e
  rw [h,e]
  by_cases k : p ∈ window z n <;> simp [k]

theorem along_mem {x : One} (h : x ∈ base) {b : ℝ} (hb : 0 ≤ b) : along b x ∈ base := by
  let r : ℝ≥0 := ⟨b,hb⟩
  have k : closure (range (ψ 0)) ⊆ (along b) ⁻¹' (base : Set One) := by
    apply closure_minimal _ (base_closed.preimage (along b).continuous)
    rintro _ ⟨f,rfl⟩
    change along (r:ℝ) (ψ 0 f) ∈ base
    rw [ψ_advance]
    exact ψ_mem _ _
  exact k (by rw [ψ_dense]; exact h)

end
end FromAxioms.NullStress
