import FromAxioms.MassiveExpansion

/-!
# Small fluctuations of a smooth energy at the vacuum

At a minimum, the second variation gives a symmetric nonnegative
operator. In a finite space of fluctuations, the standard static
kinetic term then gives an exact test for a pole at zero momentum.
This is a specific implementation of the range condition in S4.
The energy function, source and kinetic term specify the setting.
-/
namespace FromAxioms.VacuumCurvature
open Filter Topology Set FiniteGap
noncomputable section

theorem curvature {f g : ℝ → ℝ} {c : ℝ} (min : ∀ t, f 0 ≤ f t)
    (df : ∀ t, HasDerivAt f (g t) t) (dg : HasDerivAt g c 0) : 0 ≤ c := by
  have lm : IsLocalMin f 0 := Eventually.of_forall min
  have hg := lm.hasDerivAt_eq_zero (df 0)
  by_contra! hn
  have hs := ((hasDerivAt_iff_tendsto_slope.mp dg).mono_left
    (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds hn)
  obtain ⟨b,hb,neg⟩ := (nhdsGT_basis 0).eventually_iff.mp hs
  let a := b/2
  have ha : 0 < a := half_pos hb
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f g ha
    (fun t _ => (df t).continuousAt.continuousWithinAt) (fun t _ => df t)
  have h : slope g 0 t < 0 := neg (show t ∈ Ioo 0 b from
    ⟨ht.1,ht.2.trans (half_lt_self hb)⟩)
  rw [slope_def_field,hg,eq,sub_zero,sub_zero,sub_zero] at h
  exact h.not_ge (div_nonneg (div_nonneg (sub_nonneg.mpr (min a)) ha.le) ht.1.le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ)

/-- S3 written at the origin of field coordinates. -/
def vacuum := ∀ x, V 0 ≤ V x

def mass : E →ₗ[ℝ] E :=
  let _ := FiniteDimensional.complete ℝ E
  (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap.comp
    (fderiv ℝ (fderiv ℝ V) 0).toLinearMap

theorem pair (x y : E) :
    inner ℝ (mass V x) y = fderiv ℝ (fderiv ℝ V) 0 x y := by
  let _ := FiniteDimensional.complete ℝ E
  exact InnerProductSpace.toDual_symm_apply

theorem stable (smooth : ContDiff ℝ 2 V) (s3 : vacuum V) : Stable (mass V) := by
  constructor
  · intro x y
    rw [pair,real_inner_comm,pair]
    exact (smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  · intro x
    rw [pair]
    have d (t : ℝ) : HasDerivAt (fun u : ℝ => u • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    have dV := smooth.differentiable (by norm_num)
    have d2V := (smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    apply curvature (f := fun t : ℝ => V (t • x))
      (g := fun t : ℝ => fderiv ℝ V (t • x) x)
    · intro t
      rw [zero_smul]
      exact s3 _
    · intro t
      exact (dV _).hasFDerivAt.comp_hasDerivAt t (d t)
    · have hv := (d2V ((0:ℝ) • x)).hasFDerivAt.comp_hasDerivAt 0 (d 0)
      simpa [Function.comp_def] using hv.clm_apply (hasDerivAt_const (0:ℝ) x)

section Range
variable (B : E →ₗ[ℝ] E) (h : Stable B)

/-- The static Fourier equation uses k for squared spatial momentum. -/
def pole (x : E) :=
  ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, 0 < R → ∃ k ∈ Ioo (0:ℝ) δ,
    ∃ y, B y + k • y = x ∧ R < ‖y‖

def shifted (k : ℝ) (hk : 0 < k) : Gap E where
  D := B + k • LinearMap.id
  d := k
  positive := hk
  bound y := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,inner_add_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_left (h.floor y)

include h in
theorem static {k : ℝ} (hk : 0 < k) (x : E) :
    ∃! y, B y + k • y = x := by
  let D := shifted B h k hk
  have eq (y : E) : D.D y = B y + k • y := rfl
  exact ⟨D.inverse x,D.solve x,fun y hy => D.injective (by rw [eq,hy,D.solve])⟩

theorem bounded {x y : E} (hx : x ∈ (LinearMap.ker B)ᗮ) {k : ℝ} (hk : 0 < k)
    (he : B y + k • y = x) : (sector B h).d * ‖y‖ ≤ ‖x‖ := by
  have hy : y ∈ (LinearMap.ker B)ᗮ := by
    rw [← inv_smul_smul₀ hk.ne' y]
    apply Submodule.smul_mem
    rw [eq_sub_of_add_eq' he]
    exact Submodule.sub_mem _ hx (preserves B h y)
  by_cases hn : y = 0
  · simp [hn]
  have lo : (sector B h).d * ‖y‖^2 ≤ inner ℝ (B y) y := (sector B h).bound ⟨y,hy⟩
  have hi := norm_inner_le_norm (𝕜 := ℝ) x y
  rw [Real.norm_eq_abs] at hi
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [mul_assoc,← sq]
  apply lo.trans
  apply le_trans _ ((le_abs_self _).trans hi)
  rw [← he,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (by positivity)

include h in
theorem coupling (x : E) : pole B x ↔ ∃ z, B z = 0 ∧ inner ℝ z x ≠ 0 := by
  constructor
  · intro hr
    by_contra! hn
    have hx := ((LinearMap.ker B).mem_orthogonal x).mpr
      (fun z hz => hn z (LinearMap.mem_ker.mp hz))
    have hd := (sector B h).positive
    obtain ⟨k,hk,y,he,hy⟩ := hr 1 one_pos (‖x‖ / (sector B h).d + 1) (by positivity)
    have ht := bounded B h hx hk.1 he
    have hl := (div_lt_iff₀ hd).mp (show ‖x‖ / (sector B h).d < ‖y‖ by linarith)
    exact hl.not_ge (by rwa [mul_comm])
  · rintro ⟨z,hz,hx⟩ δ hδ R hR
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; simp at hx)
    have hp := abs_pos.mpr hx
    obtain ⟨k,hk,hk'⟩ := exists_between (lt_min hδ
      (div_pos hp (mul_pos hn hR)))
    obtain ⟨y,he⟩ := (static B h hk x).exists
    refine ⟨k,⟨hk,(lt_min_iff.mp hk').1⟩,y,he,?_⟩
    have hu := (lt_div_iff₀ (mul_pos hn hR)).mp (lt_min_iff.mp hk').2
    rw [← he,inner_add_right,← h.symmetric z y,hz,inner_zero_left,zero_add,
      real_inner_smul_right,abs_mul,abs_of_pos hk] at hu
    have hb := norm_inner_le_norm (𝕜 := ℝ) z y
    rw [Real.norm_eq_abs] at hb
    exact lt_of_mul_lt_mul_left
      ((lt_of_mul_lt_mul_left hu hk.le).trans_le hb) hn.le

end Range

/-- The residue is a vector, determined by the source. -/
def residue (B : E →ₗ[ℝ] E) (x : E) :=
  let _ := FiniteDimensional.complete ℝ E
  (LinearMap.ker B).starProjection x

variable (B : E →ₗ[ℝ] E) (h : Stable B)

theorem kernel (x : E) : B (residue B x) = 0 := by
  let _ := FiniteDimensional.complete ℝ E
  exact LinearMap.mem_ker.mp ((LinearMap.ker B).orthogonalProjectionOnto x).property

theorem remainder (x : E) : x - residue B x ∈ (LinearMap.ker B)ᗮ := by
  let _ := FiniteDimensional.complete ℝ E
  exact Submodule.sub_starProjection_mem_orthogonal x

theorem estimate {x y : E} {k : ℝ} (hk : 0 < k) (he : B y + k • y = x) :
    ‖y - k⁻¹ • residue B x‖ ≤ ‖x - residue B x‖ / (sector B h).d := by
  apply (le_div_iff₀ (sector B h).positive).mpr
  rw [mul_comm]
  apply bounded B h (remainder B x) hk
  rw [map_sub,map_smul,kernel,smul_zero,sub_zero,smul_sub,smul_inv_smul₀ hk.ne',
    ← add_sub_assoc,he]

include h in
theorem range_iff (x : E) : pole B x ↔ residue B x ≠ 0 := by
  rw [coupling B h x]
  constructor
  · rintro ⟨z,hz,hx⟩ he
    have hi := ((LinearMap.ker B).mem_orthogonal _).mp (remainder B x)
      z (LinearMap.mem_ker.mpr hz)
    rw [he,sub_zero] at hi
    exact hx hi
  · intro hx
    have hi := ((LinearMap.ker B).mem_orthogonal _).mp (remainder B x)
      _ (LinearMap.mem_ker.mpr (kernel B x))
    rw [inner_sub_right,sub_eq_zero] at hi
    exact ⟨_,kernel B x,hi ▸ fun he => hx (inner_self_eq_zero.mp he)⟩

/-- The static response has a unique solution at every positive
squared momentum. Removing the exact pole leaves a uniformly bounded
remainder, even when the kernel has dimension greater than one. -/
structure Response (B : E →ₗ[ℝ] E) (h : Stable B) : Prop where
  zero : ∀ x, B (residue B x) = 0
  range : ∀ x, pole B x ↔ residue B x ≠ 0
  couples : ∀ x, pole B x ↔ ∃ z, B z = 0 ∧ inner ℝ z x ≠ 0
  solve : ∀ (x : E) (k : ℝ), 0 < k → ∃! y, B y + k • y = x
  error : ∀ (x y : E) (k : ℝ), 0 < k → B y + k • y = x →
    ‖y - k⁻¹ • residue B x‖ ≤ ‖x - residue B x‖ / (sector B h).d

theorem response : Response B h :=
  ⟨kernel B,range_iff B h,coupling B h,fun x _ hk => static B h hk x,
    fun _ _ _ hk he => estimate B h hk he⟩

open QuantumConsequences QubitFromModel QuantumTheory TransitionMeter FrameDetector
  MassiveExpansion Charges ChargeTests
variable {F : ℕ → StateCount.System} {W G H : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (W →L[ℝ] W)}
    {S : Set W} {M : Model ρ S F H} {ops : Family F}

/-- MapID leading-gravity-matter-action. Start with a smooth energy
and a ground state. The static and dynamical responses use the same
mass operator. The existence of the detector follows from the finite
operational rules. The two physical probe comparisons and symmetries
of the original vertices remain explicit conditions for the estimate. -/
theorem leading_gravity_matter_action (smooth : ContDiff ℝ 2 V) (s3 : vacuum V)
    (rules : Rules M ops) {ι : Type*} [Fintype ι] (A : Sources ι (Massive (mass V))) :
    ∃ hv : Stable (mass V), Response (mass V) hv ∧
      ∃ D : Meter (ops 2), ∀ m : ℕ, 0 < m → ∀ q r : ℝ,
        probe D (copies m (family q r)) 0 → probe D (copies m (family q r)) 1 →
        (∀ i, allowed q r (A.vertex i)) →
        Consistent (family q r) ∧ law (FiniteGap.sector (mass V) hv) A := by
  have hv := stable V smooth s3
  obtain ⟨D,_,test⟩ := from_laboratories rules
  exact ⟨hv,response _ hv,D,fun m hm q r h₀ h₁ ok =>
    ⟨(test m hm q r).mp ⟨h₀,h₁⟩,
      MassiveExpansion.leading_gravity_matter_action D _ hv A hm h₀ h₁ ok⟩⟩

end
end FromAxioms.VacuumCurvature
