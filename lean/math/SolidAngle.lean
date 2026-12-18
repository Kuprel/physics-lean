import Mathlib

/-! # Integration against normalized Euclidean solid angle in dimension three -/
namespace Theory.SolidAngle
open Real MeasureTheory Metric Set Submodule
open scoped RealInnerProductSpace Pointwise
noncomputable section
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev S := ↥(sphere (0:V) 1)
abbrev A := C(S,ℝ)
abbrev σ := (volume : Measure V).toSphere

theorem area : σ.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ]
  simp only [V,finrank_euclideanSpace_fin,Measure.real,EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3),
    Nat.cast_ofNat]
  ring

theorem integrable (f : A) : Integrable f σ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def average : A →ₗ[ℝ] ℝ where
  toFun f := (∫ x, f x ∂σ) / (4*π)
  map_add' f g := by
    simp only [ContinuousMap.add_apply,integral_add (integrable f) (integrable g),add_div]
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply,integral_const_mul,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

@[simp] theorem unit : average 1 = 1 := by
  change (∫ _ : S, (1:ℝ) ∂σ) / (4*π) = 1
  rw [integral_const,area,smul_eq_mul,mul_one,div_self (by positivity)]

theorem norm (x : S) : ‖x.val‖ = 1 := by simp

def rotate (R : V ≃ₗᵢ[ℝ] V) (x : S) : S :=
  ⟨R x.val,by rw [mem_sphere,dist_zero_right,R.norm_map,norm]⟩

theorem measurable (R : V ≃ₗᵢ[ℝ] V) : Measurable (rotate R) :=
  (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem invariant (R : V ≃ₗᵢ[ℝ] V) : σ.map (rotate R) = σ := by
  have cone (s : Set S) :
      Ioo (0:ℝ) 1 • (Subtype.val '' (rotate R ⁻¹' s)) =
        R ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext z
    constructor
    · rintro ⟨t,ht,_,⟨x,hx,rfl⟩,rfl⟩
      change R (t • x.val) ∈ Ioo (0:ℝ) 1 • (Subtype.val '' s)
      rw [R.map_smul]
      exact ⟨t,ht,_,⟨rotate R x,hx,rfl⟩,rfl⟩
    · rintro ⟨t,ht,_,⟨x,hx,rfl⟩,hz⟩
      refine ⟨t,ht,_,⟨rotate R.symm x,?_,rfl⟩,?_⟩
      · change rotate R (rotate R.symm x) ∈ s
        simpa [rotate] using hx
      · apply R.injective
        simpa [rotate] using hz
  ext s hs
  rw [Measure.map_apply (measurable R) hs,Measure.toSphere_apply' _ ((measurable R) hs),
    Measure.toSphere_apply' _ hs,cone,R.measurePreserving.measure_preimage_emb
      R.toHomeomorph.measurableEmbedding]

def lin : V →ₗ[ℝ] A where
  toFun v := ⟨fun x => ⟪v,x.val⟫,by fun_prop⟩
  map_add' v w := by ext x; simp [inner_add_left]
  map_smul' c v := by ext x; simp [real_inner_smul_left]

abbrev axis (i : Fin 3) : V := EuclideanSpace.single i 1
def n (i : Fin 3) := lin (axis i)

theorem n_apply (i : Fin 3) (x : S) : n i x = x.val i := by
  change ⟪axis i,x.val⟫ = _
  simp [axis,EuclideanSpace.inner_single_left]

theorem length : ∑ i, n i ^ 2 = 1 := by
  ext x
  have h := EuclideanSpace.real_norm_sq_eq x.val
  rw [norm,one_pow] at h
  simpa [ContinuousMap.sum_apply,n_apply] using h.symm

theorem equal_moment (k : ℕ) (v w : V) (he : ‖v‖ = ‖w‖) :
    average (lin v ^ k) = average (lin w ^ k) := by
  let R := reflection (ℝ ∙ (v-w))ᗮ
  have hr : R v = w := reflection_sub he
  have h := integral_map (μ := σ) (measurable R).aemeasurable
    (f := ⇑(lin w ^ k)) (lin w ^ k).continuous.aestronglyMeasurable
  rw [invariant] at h
  change (∫ x, (lin v ^ k) x ∂σ)/(4*π) = (∫ x, (lin w ^ k) x ∂σ)/(4*π)
  apply congrArg (fun z : ℝ => z / (4*π))
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ContinuousMap.pow_apply]
  change ⟪v,x.val⟫^k = ⟪w,R x.val⟫^k
  rw [← hr, R.inner_map_map]

theorem moment (k : ℕ) (v : V) :
    average (lin v ^ k) = ‖v‖ ^ k * average (n 0 ^ k) := by
  rw [equal_moment k v (‖v‖ • axis 0) (by simp [axis,norm_smul]), map_smul, smul_pow,
    map_smul,smul_eq_mul,n]

theorem diagonal (i : Fin 3) (k : ℕ) :
    average (n i ^ k) = average (n 0 ^ k) :=
  equal_moment k _ _ (by simp [axis])

theorem second (v : V) : average (lin v ^ 2) = ⟪v,v⟫ / 3 := by
  have h := congrArg average length
  rw [map_sum,unit] at h
  simp_rw [diagonal _ 2] at h
  simp only [Fin.sum_univ_three] at h
  rw [moment,real_inner_self_eq_norm_sq]
  linear_combination ‖v‖^2 / 3 * h

end
end Theory.SolidAngle
