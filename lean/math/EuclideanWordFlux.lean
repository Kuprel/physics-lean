import math.EuclideanWordBessel
import math.SmoothedLimit

/-!
# Two-dimensional lattice gauge theory on a circle

On a spatial circle the gauge-invariant states of two-dimensional lattice gauge theory are
functions of the holonomy. In the basis of electric fluxes, the characters of the gauge group,
a lattice time step is diagonal and a Wilson loop around the circle shifts the flux by one unit.

For the gauge group U(1) the fluxes are the integers. Over `n` plaquettes flux `m` is damped by
`r β |m| ^ n`, and the probe `(1 + cos (Θ - x))/2` of the holonomy `Θ` acts as
`1/2 + (e^{-ix} S + e^{ix} S⁻¹)/4` with the flux shift `S`. For SU(2) the fluxes are the spins
`j/2`, the damping is `s β j ^ n`, and the probe `(1 + c cos Θ)/2` acts with the one-sided shift.

When the spacing is removed with `n/β → τ`, every separated table converges to the table of the
continuum theory, in which flux `m` costs energy `τ m²/2` (for SU(2), `τ j(j+2)/2`). The
responses to every smooth compactly supported source then converge to the continuum responses.
-/
namespace Theory.EuclideanWord.Flux
noncomputable section
set_option autoImplicit false

open Filter Topology Bessel SpatialSource
open scoped InnerProductSpace ComplexConjugate ComplexOrder

/-- Square-summable sequences indexed by the electric flux. -/
abbrev L2 (I : Type) := lp (fun _ : I => ℂ) 2

variable {I : Type}

theorem toReal_two : (2 : ENNReal).toReal = 2 := by norm_num

theorem toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

/-! ## Diagonal operators -/

section Diag

theorem mem_diag (d : I → ℝ) (h1 : ∀ i, |d i| ≤ 1) (v : L2 I) :
    Memℓp (fun i => (d i : ℂ) * v i) 2 :=
  (lp.memℓp v).mono' fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 i)

/-- Multiplication of each coordinate by a real number of modulus at most one. -/
def diag (d : I → ℝ) (h1 : ∀ i, |d i| ≤ 1) : L2 I →L[ℂ] L2 I :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun i => (d i : ℂ) * v i, mem_diag d h1 v⟩
      map_add' := fun u v => lp.ext <| funext fun i => by
        show (d i : ℂ) * (u + v) i = (d i : ℂ) * u i + (d i : ℂ) * v i
        rw [FunLike.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun a v => lp.ext <| funext fun i => by
        show (d i : ℂ) * (a • v) i = a • ((d i : ℂ) * v i)
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1 fun v => by
      rw [one_mul]
      refine lp.norm_mono two_ne_zero fun i => ?_
      show ‖(d i : ℂ) * v i‖ ≤ ‖v i‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (h1 i)

theorem diag_apply (d : I → ℝ) (h1 : ∀ i, |d i| ≤ 1) (v : L2 I) (i : I) :
    diag d h1 v i = (d i : ℂ) * v i := rfl

theorem diag_norm (d : I → ℝ) (h1 : ∀ i, |d i| ≤ 1) : ‖diag d h1‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem diag_symm (d : I → ℝ) (h1 : ∀ i, |d i| ≤ 1) (u v : L2 I) :
    ⟪diag d h1 u, v⟫_ℂ = ⟪u, diag d h1 v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext i
  rw [diag_apply, diag_apply]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem diag_pos (d : I → ℝ) (h1 : ∀ i, |d i| ≤ 1) (h0 : ∀ i, 0 ≤ d i) :
    (diag d h1).IsPositive := by
  have hs : ∀ i, |Real.sqrt (d i)| ≤ 1 := fun i => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact (le_abs_self _).trans (h1 i)
  have e : ∀ v, diag d h1 v =
      diag (fun i => Real.sqrt (d i)) hs (diag (fun i => Real.sqrt (d i)) hs v) :=
    fun v => lp.ext <| funext fun i => by
      show (d i : ℂ) * v i = (Real.sqrt (d i) : ℂ) * ((Real.sqrt (d i) : ℂ) * v i)
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (h0 i)]
  refine ⟨fun u v => diag_symm d h1 u v, fun v => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, e, diag_symm]
  exact inner_self_nonneg

theorem diag_single [DecidableEq I] (d : I → ℝ) (h1 : ∀ i, |d i| ≤ 1) (i : I) (a : ℂ) :
    diag d h1 (lp.single 2 i a) = (d i : ℂ) • lp.single 2 i a := by
  refine lp.ext (funext fun j => ?_)
  rw [diag_apply, FunLike.coe_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

end Diag

/-! ## The flux shift and its adjoint -/

section Shift
variable (σ : I → I) (hσ : Function.Injective σ)

include hσ in
theorem extend_norm (v : I → ℂ) (i : I) :
    ‖Function.extend σ v 0 i‖ ^ (2:ℝ) = Function.extend σ (fun j => ‖v j‖ ^ (2:ℝ)) 0 i := by
  by_cases h : ∃ j, σ j = i
  · obtain ⟨j, rfl⟩ := h
    rw [hσ.extend_apply, hσ.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    simp

include hσ in
theorem mem_shift (v : L2 I) : Memℓp (Function.extend σ (⇑v) 0) 2 := by
  rw [memℓp_gen_iff toReal_pos, toReal_two]
  have hv := (lp.memℓp v).summable toReal_pos
  rw [toReal_two] at hv
  simp_rw [extend_norm σ hσ]
  exact (summable_extend_zero hσ).mpr hv

/-- The isometry sending the basis vector at `i` to the one at `σ i`. -/
def shift : L2 I →L[ℂ] L2 I :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨Function.extend σ v 0, mem_shift σ hσ v⟩
      map_add' := fun u v => lp.ext <| funext fun i => by
        show Function.extend σ (⇑(u + v)) 0 i =
          Function.extend σ (⇑u) 0 i + Function.extend σ (⇑v) 0 i
        by_cases h : ∃ j, σ j = i
        · obtain ⟨j, rfl⟩ := h
          rw [hσ.extend_apply, hσ.extend_apply, hσ.extend_apply, FunLike.coe_add, Pi.add_apply]
        · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h,
            Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
      map_smul' := fun a v => lp.ext <| funext fun i => by
        show Function.extend σ (⇑(a • v)) 0 i = a • Function.extend σ (⇑v) 0 i
        by_cases h : ∃ j, σ j = i
        · obtain ⟨j, rfl⟩ := h
          rw [hσ.extend_apply, hσ.extend_apply, FunLike.coe_smul, Pi.smul_apply]
        · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Pi.zero_apply,
            smul_zero] }
    1 fun v => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le toReal_pos (norm_nonneg _) (le_of_eq ?_)
      show ∑' i, ‖Function.extend σ (⇑v) 0 i‖ ^ (2:ENNReal).toReal = ‖v‖ ^ (2:ENNReal).toReal
      rw [lp.norm_rpow_eq_tsum toReal_pos, toReal_two]
      simp_rw [extend_norm σ hσ]
      exact tsum_extend_zero hσ _

theorem shift_norm : ‖shift σ hσ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem shift_apply (v : L2 I) (k : I) : shift σ hσ v k = Function.extend σ (⇑v) 0 k := rfl

theorem shift_single [DecidableEq I] (i : I) (a : ℂ) :
    shift σ hσ (lp.single 2 i a) = lp.single 2 (σ i) a := by
  refine lp.ext (funext fun k => ?_)
  rw [shift_apply]
  by_cases h : ∃ j, σ j = k
  · obtain ⟨j, rfl⟩ := h
    rw [hσ.extend_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    simp only [hσ.eq_iff]
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, lp.single_apply, Pi.single_apply,
      ite_eq_right (fun e => h ⟨i, e.symm⟩)]

include hσ in
theorem mem_back (v : L2 I) : Memℓp (fun j => v (σ j)) 2 := by
  rw [memℓp_gen_iff toReal_pos, toReal_two]
  have hv := (lp.memℓp v).summable toReal_pos
  rw [toReal_two] at hv
  exact hv.comp_injective hσ

/-- The adjoint of the shift. -/
def back : L2 I →L[ℂ] L2 I :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun j => v (σ j), mem_back σ hσ v⟩
      map_add' := fun _ _ => lp.ext <| funext fun _ => rfl
      map_smul' := fun _ _ => lp.ext <| funext fun _ => rfl }
    1 fun v => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le toReal_pos (norm_nonneg _) ?_
      show ∑' j, ‖v (σ j)‖ ^ (2:ENNReal).toReal ≤ ‖v‖ ^ (2:ENNReal).toReal
      rw [lp.norm_rpow_eq_tsum toReal_pos]
      exact tsum_comp_le_tsum_of_inj ((lp.memℓp v).summable toReal_pos)
        (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hσ

theorem back_norm : ‖back σ hσ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem back_apply (v : L2 I) (k : I) : back σ hσ v k = v (σ k) := rfl

theorem back_single_of [DecidableEq I] (j : I) (a : ℂ) :
    back σ hσ (lp.single 2 (σ j) a) = lp.single 2 j a := by
  refine lp.ext (funext fun k => ?_)
  rw [back_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  simp only [hσ.eq_iff]

theorem back_single_not [DecidableEq I] (i : I) (a : ℂ) (h : ¬∃ j, σ j = i) :
    back σ hσ (lp.single 2 i a) = 0 := by
  refine lp.ext (funext fun k => ?_)
  rw [back_apply, lp.single_apply, Pi.single_apply, ite_eq_right (fun e => h ⟨k, e⟩), lp.coeFn_zero,
    Pi.zero_apply]

theorem shift_adjoint (v u : L2 I) : ⟪shift σ hσ v, u⟫_ℂ = ⟪v, back σ hσ u⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  show ∑' i, ⟪Function.extend σ (⇑v) 0 i, u i⟫_ℂ = ∑' j, ⟪v j, u (σ j)⟫_ℂ
  rw [← hσ.tsum_eq (f := fun i => ⟪Function.extend σ (⇑v) 0 i, u i⟫_ℂ)]
  · simp only [hσ.extend_apply]
  · intro i hi
    rw [Function.mem_support] at hi
    by_contra h
    rw [Set.mem_range] at h
    exact hi (by
      show ⟪Function.extend σ (⇑v) 0 i, u i⟫_ℂ = 0
      rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, inner_zero_left])

/-! ## Wilson-loop probes -/

/-- The real part `(q W + conj q W⁻¹)/2` of a Wilson loop `W` with phase `q`. -/
def loop (q : ℂ) : L2 I →L[ℂ] L2 I := (1/2 : ℂ) • (q • shift σ hσ + conj q • back σ hσ)

theorem loop_apply (q : ℂ) (v : L2 I) :
    loop σ hσ q v = (1/2 : ℂ) • (q • shift σ hσ v + conj q • back σ hσ v) := rfl

theorem loop_symm (q : ℂ) (v u : L2 I) : ⟪loop σ hσ q v, u⟫_ℂ = ⟪v, loop σ hσ q u⟫_ℂ := by
  have hb : ⟪back σ hσ v, u⟫_ℂ = ⟪v, shift σ hσ u⟫_ℂ := by
    rw [← inner_conj_symm, ← shift_adjoint σ hσ u v, inner_conj_symm]
  simp only [loop_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [shift_adjoint, hb]
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_conj]
  ring

theorem loop_norm (q : ℂ) (hq : ‖q‖ ≤ 1) (v : L2 I) : ‖loop σ hσ q v‖ ≤ ‖v‖ := by
  have hS := (shift σ hσ).le_of_opNorm_le (shift_norm σ hσ) v
  have hB := (back σ hσ).le_of_opNorm_le (back_norm σ hσ) v
  have h2 : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
  calc ‖loop σ hσ q v‖ ≤ ‖(1/2 : ℂ)‖ * (‖q • shift σ hσ v‖ + ‖conj q • back σ hσ v‖) := by
        rw [loop_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = 1/2 * (‖q‖ * ‖shift σ hσ v‖ + ‖q‖ * ‖back σ hσ v‖) := by
        rw [h2, norm_smul, norm_smul, RCLike.norm_conj]
    _ ≤ 1/2 * (1 * (1 * ‖v‖) + 1 * (1 * ‖v‖)) := by gcongr
    _ = ‖v‖ := by ring

theorem loop_cont : Continuous (loop σ hσ) := by
  show Continuous fun q : ℂ => (1/2 : ℂ) • (q • shift σ hσ + conj q • back σ hσ)
  have h1 : Continuous fun q : ℂ => q • shift σ hσ := continuous_id.smul continuous_const
  have h2 : Continuous fun q : ℂ => conj q • back σ hσ :=
    Complex.continuous_conj.smul continuous_const
  exact (h1.add h2).const_smul (1/2 : ℂ)

/-- The probe `(1 + Re (q W))/2` of a Wilson loop `W`. -/
def probe (q : ℂ) : L2 I →L[ℂ] L2 I :=
  (1/2 : ℂ) • (ContinuousLinearMap.id ℂ (L2 I) + loop σ hσ q)

theorem probe_apply (q : ℂ) (v : L2 I) :
    probe σ hσ q v = (1/2 : ℂ) • (v + loop σ hσ q v) := rfl

theorem one_add_pos (q : ℂ) (hq : ‖q‖ ≤ 1) :
    (ContinuousLinearMap.id ℂ (L2 I) + loop σ hσ q).IsPositive := by
  refine ⟨fun v u => ?_, fun v => ?_⟩
  · show ⟪v + loop σ hσ q v, u⟫_ℂ = ⟪v, u + loop σ hσ q u⟫_ℂ
    rw [inner_add_left, inner_add_right, loop_symm]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    show 0 ≤ RCLike.re ⟪v + loop σ hσ q v, v⟫_ℂ
    rw [inner_add_left, map_add, inner_self_eq_norm_sq]
    have h1 := RCLike.abs_re_le_norm ⟪loop σ hσ q v, v⟫_ℂ
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (loop σ hσ q v) v
    have h3 := loop_norm σ hσ q hq v
    have h4 := neg_abs_le (RCLike.re ⟪loop σ hσ q v, v⟫_ℂ)
    nlinarith [norm_nonneg v, norm_nonneg (loop σ hσ q v)]

theorem probe_pos (q : ℂ) (hq : ‖q‖ ≤ 1) : (probe σ hσ q).IsPositive :=
  (one_add_pos σ hσ q hq).smul_of_nonneg (by rw [Complex.nonneg_iff]; norm_num)

theorem probe_norm (q : ℂ) (hq : ‖q‖ ≤ 1) : ‖probe σ hσ q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h2 : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
  rw [probe_apply, norm_smul, h2, one_mul]
  have := norm_add_le v (loop σ hσ q v)
  have := loop_norm σ hσ q hq v
  linarith

theorem probe_cont : Continuous (probe σ hσ) := by
  show Continuous fun q : ℂ => (1/2 : ℂ) • (ContinuousLinearMap.id ℂ (L2 I) + loop σ hσ q)
  exact (continuous_const.add (loop_cont σ hσ)).const_smul (1/2 : ℂ)

/-! ## Finite combinations of basis vectors -/

variable [DecidableEq I]

/-- Finite combinations of basis vectors. -/
abbrev fin : Submodule ℂ (L2 I) :=
  Submodule.span ℂ (Set.range fun i : I => lp.single 2 i (1 : ℂ))

theorem single_mem (i : I) (a : ℂ) : lp.single 2 i a ∈ (fin : Submodule ℂ (L2 I)) := by
  have : (lp.single 2 i a : L2 I) = a • (lp.single 2 i (1 : ℂ) : L2 I) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_of_mem ⟨i, rfl⟩)

theorem map_fin (T : L2 I →L[ℂ] L2 I)
    (h : ∀ i, T (lp.single 2 i 1) ∈ (fin : Submodule ℂ (L2 I))) {v : L2 I}
    (hv : v ∈ (fin : Submodule ℂ (L2 I))) : T v ∈ (fin : Submodule ℂ (L2 I)) := by
  have : (fin : Submodule ℂ (L2 I)) ≤ Submodule.comap (T : L2 I →ₗ[ℂ] L2 I) fin :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact this hv

theorem shift_mem {v : L2 I} (hv : v ∈ (fin : Submodule ℂ (L2 I))) :
    shift σ hσ v ∈ (fin : Submodule ℂ (L2 I)) :=
  map_fin _ (fun i => by rw [shift_single]; exact single_mem _ _) hv

theorem back_mem {v : L2 I} (hv : v ∈ (fin : Submodule ℂ (L2 I))) :
    back σ hσ v ∈ (fin : Submodule ℂ (L2 I)) := by
  refine map_fin _ (fun i => ?_) hv
  by_cases h : ∃ j, σ j = i
  · obtain ⟨j, rfl⟩ := h
    rw [back_single_of]; exact single_mem _ _
  · rw [back_single_not σ hσ i 1 h]; exact Submodule.zero_mem _

theorem loop_mem (q : ℂ) {v : L2 I} (hv : v ∈ (fin : Submodule ℂ (L2 I))) :
    loop σ hσ q v ∈ (fin : Submodule ℂ (L2 I)) := by
  rw [loop_apply]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (shift_mem σ hσ hv))
    (Submodule.smul_mem _ _ (back_mem σ hσ hv)))

theorem probe_mem (q : ℂ) {v : L2 I} (hv : v ∈ (fin : Submodule ℂ (L2 I))) :
    probe σ hσ q v ∈ (fin : Submodule ℂ (L2 I)) := by
  rw [probe_apply]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hv (loop_mem σ hσ q hv))

end Shift

section Fin
variable [DecidableEq I]

theorem diag_mem (d : I → ℝ) (h1 : ∀ i, |d i| ≤ 1) {v : L2 I}
    (hv : v ∈ (fin : Submodule ℂ (L2 I))) : diag d h1 v ∈ (fin : Submodule ℂ (L2 I)) :=
  map_fin _ (fun i => by rw [diag_single]; exact Submodule.smul_mem _ _ (single_mem _ _)) hv

theorem diag_tendsto {ι : Type*} {l : Filter ι} {d : ι → I → ℝ} {d' : I → ℝ}
    (h1 : ∀ k i, |d k i| ≤ 1) (h1' : ∀ i, |d' i| ≤ 1)
    (hd : ∀ i, Tendsto (fun k => d k i) l (𝓝 (d' i))) {v : L2 I}
    (hv : v ∈ (fin : Submodule ℂ (L2 I))) :
    Tendsto (fun k => diag (d k) (h1 k) v) l (𝓝 (diag d' h1' v)) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp only [diag_single]
    exact ((Complex.continuous_ofReal.tendsto _).comp (hd i)).smul_const _
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul a x _ hx => simp only [map_smul]; exact hx.const_smul a

end Fin

/-! ## Convergence of tables -/

section Converge
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Samples with a common vacuum and common probes, whose transfer operators converge on an
invariant subspace containing the vacuum, have converging states. -/
theorem states_tendsto {ι : Type*} {l : Filter ι} (M : ι → Sample X H) (N : Sample X H)
    (hΩ : ∀ k, (M k).Ω = N.Ω) (hA : ∀ k, (M k).A = N.A) (D : Submodule ℂ H)
    (hΩD : N.Ω ∈ D) (hTD : ∀ v ∈ D, N.T v ∈ D) (hAD : ∀ i, ∀ v ∈ D, N.A i v ∈ D)
    (hc : ∀ v ∈ D, Tendsto (fun k => (M k).T v) l (𝓝 (N.T v))) (w : List (Symbol X)) :
    N.state w ∈ D ∧ Tendsto (fun k => (M k).state w) l (𝓝 (N.state w)) := by
  have step : ∀ (x : H) (xs : ι → H), x ∈ D → Tendsto xs l (𝓝 x) →
      Tendsto (fun k => (M k).T (xs k)) l (𝓝 (N.T x)) := by
    intro x xs hx hxs
    have h1 : Tendsto (fun k => (M k).T (xs k - x)) l (𝓝 0) :=
      squeeze_zero_norm (fun k => by simpa using (M k).T.le_of_opNorm_le (M k).bound (xs k - x))
        (tendsto_iff_norm_sub_tendsto_zero.mp hxs)
    have h2 := h1.add (hc x hx)
    rw [zero_add] at h2
    refine h2.congr fun k => ?_
    rw [map_sub, sub_add_cancel]
  induction w with
  | nil =>
    refine ⟨hΩD, ?_⟩
    show Tendsto (fun k => (M k).Ω) l (𝓝 N.Ω)
    simp only [hΩ]
    exact tendsto_const_nhds
  | cons a w ih =>
    obtain ⟨hm, ht⟩ := ih
    cases a with
    | none => exact ⟨hTD _ hm, step _ _ hm ht⟩
    | some i =>
      have t1 := step _ _ hm ht
      have t2 : Tendsto (fun k => N.A i ((M k).T ((M k).state w))) l
          (𝓝 (N.A i (N.T (N.state w)))) := ((N.A i).continuous.tendsto _).comp t1
      have m2 := hAD i _ (hTD _ hm)
      refine ⟨hTD _ m2, (step _ _ m2 t2).congr fun k => ?_⟩
      show (M k).T (N.A i ((M k).T ((M k).state w))) =
        (M k).T ((M k).A i ((M k).T ((M k).state w)))
      rw [hA k]

theorem tables_tendsto {ι : Type*} {l : Filter ι} (M : ι → Sample X H) (N : Sample X H)
    (hΩ : ∀ k, (M k).Ω = N.Ω) (hA : ∀ k, (M k).A = N.A) (D : Submodule ℂ H)
    (hΩD : N.Ω ∈ D) (hTD : ∀ v ∈ D, N.T v ∈ D) (hAD : ∀ i, ∀ v ∈ D, N.A i v ∈ D)
    (hc : ∀ v ∈ D, Tendsto (fun k => (M k).T v) l (𝓝 (N.T v))) (w : List (Symbol X)) :
    Tendsto (fun k => (M k).table w) l (𝓝 (N.table w)) := by
  have h := (states_tendsto M N hΩ hA D hΩD hTD hAD hc w).2
  refine ((tendsto_const_nhds (x := N.Ω)).inner (𝕜 := ℂ) h).congr fun k => ?_
  show ⟪N.Ω, (M k).state w⟫_ℂ = ⟪(M k).Ω, (M k).state w⟫_ℂ
  rw [hΩ k]

end Converge

/-! ## Flux models -/

section Model
variable [DecidableEq I] (σ : I → I) (hσ : Function.Injective σ) {X : Type*}

theorem abs_le_one {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : |d| ≤ 1 := by
  rw [abs_of_nonneg h0]; exact h1

/-- The flux model with transfer factors `d`, vacuum flux `i₀` and probes `probe (q x)`. -/
def model (d : I → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) (i₀ : I) (hd : d i₀ = 1)
    (q : X → ℂ) (hq : ∀ x, ‖q x‖ ≤ 1) : Sample X (L2 I) where
  T := diag d fun i => abs_le_one (h0 i) (h1 i)
  pos := diag_pos d _ h0
  bound := diag_norm d _
  Ω := lp.single 2 i₀ 1
  normalized := by rw [lp.norm_single (by norm_num)]; simp
  fixed := by rw [diag_single, hd]; simp
  A x := probe σ hσ (q x)
  positive x := probe_pos σ hσ (q x) (hq x)
  contraction x := probe_norm σ hσ (q x) (hq x)

theorem model_tendsto {ι : Type*} {l : Filter ι} (d : ι → I → ℝ) (h0 : ∀ k i, 0 ≤ d k i)
    (h1 : ∀ k i, d k i ≤ 1) (d' : I → ℝ) (h0' : ∀ i, 0 ≤ d' i) (h1' : ∀ i, d' i ≤ 1) (i₀ : I)
    (hd : ∀ k, d k i₀ = 1) (hd' : d' i₀ = 1) (q : X → ℂ) (hq : ∀ x, ‖q x‖ ≤ 1)
    (hlim : ∀ i, Tendsto (fun k => d k i) l (𝓝 (d' i))) (w : List (Symbol X)) :
    Tendsto (fun k => (model σ hσ (d k) (h0 k) (h1 k) i₀ (hd k) q hq).table w) l
      (𝓝 ((model σ hσ d' h0' h1' i₀ hd' q hq).table w)) :=
  tables_tendsto (fun k => model σ hσ (d k) (h0 k) (h1 k) i₀ (hd k) q hq)
    (model σ hσ d' h0' h1' i₀ hd' q hq) (fun _ => rfl) (fun _ => rfl) fin (single_mem _ _)
    (fun _ hv => diag_mem d' (fun i => abs_le_one (h0' i) (h1' i)) hv)
    (fun x _ hv => probe_mem σ hσ (q x) hv)
    (fun _ hv => diag_tendsto (fun k i => abs_le_one (h0 k i) (h1 k i))
      (fun i => abs_le_one (h0' i) (h1' i)) hlim hv) w

/-- The cyclic system reconstructed from a sample with continuous probes. -/
def system {Y : Type} [TopologicalSpace Y] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : Sample Y H) (hc : Continuous M.A) : System Y where
  E := M.admissible.H
  M := M.admissible.sample
  cyclic := M.admissible.cyclic
  cont := M.admissible.regular_iff.mp (M.regular hc)

theorem system_table {Y : Type} [TopologicalSpace Y] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : Sample Y H) (hc : Continuous M.A) :
    (system M hc).M.table = M.table := M.admissible.reproduce

end Model

/-! ## The gauge group U(1) -/

section U1

theorem succ_injective : Function.Injective (fun m : ℤ => m + 1) := add_left_injective 1

/-- The phase of the Wilson-loop probe `(1 + cos (Θ - x))/2`. -/
def phase (x : ℝ) : ℂ := Complex.exp (-(x * Complex.I))

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, Complex.norm_exp]; simp

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

theorem natAbs_sq (m : ℤ) : ((m.natAbs : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]

/-- Compact U(1) lattice gauge theory on a circle, with `n` plaquettes per unit of time. -/
def u1 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) : Sample ℝ (L2 ℤ) :=
  model (fun m : ℤ => m + 1) succ_injective (fun m => r β m.natAbs ^ n)
    (fun _ => pow_nonneg (r_nonneg hβ _) n) (fun _ => pow_le_one₀ (r_nonneg hβ _) (r_le β _))
    0 (by simp [r_zero]) phase fun x => (phase_norm x).le

theorem limit_le {τ : ℝ} (hτ : 0 ≤ τ) (e : ℝ) (he : 0 ≤ e) : Real.exp (-(τ * e)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ he))

/-- The continuum theory: flux `m` has energy `τ m²/2` per unit of time. -/
def u1Limit (τ : ℝ) (hτ : 0 ≤ τ) : Sample ℝ (L2 ℤ) :=
  model (fun m : ℤ => m + 1) succ_injective (fun m => Real.exp (-(τ * ((m:ℝ) ^ 2 / 2))))
    (fun _ => (Real.exp_pos _).le) (fun m => limit_le hτ _ (by positivity))
    0 (by simp) phase fun x => (phase_norm x).le

theorem u1_cont (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) : Continuous (u1 β hβ n).A :=
  (probe_cont _ succ_injective).comp phase_cont

theorem u1Limit_cont (τ : ℝ) (hτ : 0 ≤ τ) : Continuous (u1Limit τ hτ).A :=
  (probe_cont _ succ_injective).comp phase_cont

/-- **Continuum limit of the abelian theory.** If `β → ∞` and `n/β → τ`, every separated
table of the lattice theory converges to the table of the continuum theory. -/
theorem u1_tendsto {ι : Type*} {l : Filter ι} {β : ι → ℝ} {n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hτ : 0 ≤ τ) (hβ : Tendsto β l atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (w : List (Symbol ℝ)) :
    Tendsto (fun k => (u1 (β k) (hβ0 k) (n k)).table w) l (𝓝 ((u1Limit τ hτ).table w)) :=
  model_tendsto (fun m : ℤ => m + 1) succ_injective (fun k m => r (β k) m.natAbs ^ n k)
    (fun k _ => pow_nonneg (r_nonneg (hβ0 k) _) _)
    (fun k _ => pow_le_one₀ (r_nonneg (hβ0 k) _) (r_le _ _))
    (fun m => Real.exp (-(τ * ((m:ℝ) ^ 2 / 2)))) (fun _ => (Real.exp_pos _).le)
    (fun _ => limit_le hτ _ (by positivity)) 0 (fun _ => by simp [r_zero]) (by simp) phase
    (fun x => (phase_norm x).le)
    (fun m => by
      have h := u1_limit hβ hn m.natAbs
      rwa [natAbs_sq] at h) w

/-- **Smooth predictions of the abelian theory converge** to those of the continuum theory. -/
theorem u1_smooth {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {β : ι → ℝ} {n : ι → ℕ}
    {τ : ℝ} (hβ0 : ∀ k, 0 ≤ β k) (hτ : 0 ≤ τ) (hβ : Tendsto β l atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (J : Source ℝ) :
    Tendsto (fun k => Sample.sources (system _ (u1_cont (β k) (hβ0 k) (n k))).cyclic J) l
      (𝓝 (Sample.sources (system _ (u1Limit_cont τ hτ)).cyclic J)) :=
  sources_tendsto _ _ (fun v => by
    simpa only [system_table] using u1_tendsto hβ0 hτ hβ hn v) J

end U1

/-! ## The gauge group SU(2) -/

section SU2

/-- The probe `(1 + c cos Θ)/2` of the SU(2) holonomy, with `c = cos x`. -/
def strength (x : ℝ) : ℂ := (Real.cos x : ℂ)

theorem strength_norm (x : ℝ) : ‖strength x‖ ≤ 1 := by
  rw [strength, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one x

theorem strength_cont : Continuous strength := by unfold strength; fun_prop

/-- SU(2) lattice gauge theory on a circle, with `n` plaquettes per unit of time. -/
def su2 (β : ℝ) (hβ : 0 < β) (n : ℕ) : Sample ℝ (L2 ℕ) :=
  model Nat.succ Nat.succ_injective (fun j => s β j ^ n) (fun _ => pow_nonneg (s_nonneg hβ _) n)
    (fun _ => pow_le_one₀ (s_nonneg hβ _) (s_le hβ _)) 0 (by simp [s_zero hβ]) strength
    strength_norm

/-- The continuum theory: spin `j/2` has energy `τ j(j+2)/2` per unit of time. -/
def su2Limit (τ : ℝ) (hτ : 0 ≤ τ) : Sample ℝ (L2 ℕ) :=
  model Nat.succ Nat.succ_injective (fun j => Real.exp (-(τ * ((j:ℝ) * (j + 2) / 2))))
    (fun _ => (Real.exp_pos _).le) (fun _ => limit_le hτ _ (by positivity)) 0 (by simp)
    strength strength_norm

theorem su2_cont (β : ℝ) (hβ : 0 < β) (n : ℕ) : Continuous (su2 β hβ n).A :=
  (probe_cont _ Nat.succ_injective).comp strength_cont

theorem su2Limit_cont (τ : ℝ) (hτ : 0 ≤ τ) : Continuous (su2Limit τ hτ).A :=
  (probe_cont _ Nat.succ_injective).comp strength_cont

/-- **Continuum limit of the SU(2) theory.** -/
theorem su2_tendsto {ι : Type*} {l : Filter ι} {β : ι → ℝ} {n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 < β k) (hτ : 0 ≤ τ) (hβ : Tendsto β l atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (w : List (Symbol ℝ)) :
    Tendsto (fun k => (su2 (β k) (hβ0 k) (n k)).table w) l (𝓝 ((su2Limit τ hτ).table w)) :=
  model_tendsto Nat.succ Nat.succ_injective (fun k j => s (β k) j ^ n k)
    (fun k _ => pow_nonneg (s_nonneg (hβ0 k) _) _)
    (fun k _ => pow_le_one₀ (s_nonneg (hβ0 k) _) (s_le (hβ0 k) _))
    (fun j => Real.exp (-(τ * ((j:ℝ) * (j + 2) / 2)))) (fun _ => (Real.exp_pos _).le)
    (fun _ => limit_le hτ _ (by positivity)) 0 (fun k => by simp [s_zero (hβ0 k)]) (by simp)
    strength strength_norm (fun j => su2_limit hβ hn j) w

/-- **Smooth predictions of the SU(2) theory converge** to those of the continuum theory. -/
theorem su2_smooth {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {β : ι → ℝ} {n : ι → ℕ}
    {τ : ℝ} (hβ0 : ∀ k, 0 < β k) (hτ : 0 ≤ τ) (hβ : Tendsto β l atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (J : Source ℝ) :
    Tendsto (fun k => Sample.sources (system _ (su2_cont (β k) (hβ0 k) (n k))).cyclic J) l
      (𝓝 (Sample.sources (system _ (su2Limit_cont τ hτ)).cyclic J)) :=
  sources_tendsto _ _ (fun v => by
    simpa only [system_table] using su2_tendsto hβ0 hτ hβ hn v) J

end SU2

end
end Theory.EuclideanWord.Flux
