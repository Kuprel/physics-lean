import FromAxioms.SmoothParameterIntegral

/-!
# The vector potential on a star-shaped chart

Contract a smooth closed two-form along straight segments from `a`.
Differentiating the radial integral turns the curl into the endpoint
difference of `t² F(a + t(x − a))`.
-/
namespace FromAxioms.MaxwellPotential
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev One (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E → E →L[ℝ] ℝ
abbrev Two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E → E →L[ℝ] E →L[ℝ] ℝ

def curl (A : One E) (x u v : E) : ℝ :=
  fderiv ℝ A x u v - fderiv ℝ A x v u

structure Closed (U : Set E) (F : Two E) : Prop where
  smooth : ContDiffOn ℝ ∞ F U
  skew : ∀ x ∈ U, ∀ u v, F x u v = -F x v u
  cyclic : ∀ x ∈ U, ∀ u v w, fderiv ℝ F x u w v - fderiv ℝ F x v w u = fderiv ℝ F x w u v

def Potential (U : Set E) (F : Two E) (A : One E) : Prop :=
  ContDiffOn ℝ ∞ A U ∧ ∀ x ∈ U, ∀ u v, curl A x u v = F x u v

def ray (a x : E) (t : ℝ) := a + t • (x - a)

def kernel (F : Two E) (a : E) (p : E × ℝ) : E →L[ℝ] ℝ :=
  p.2 • F (ray a p.1 p.2) (p.1 - a)

def radial (F : Two E) (a x : E) := ∫ t in Icc (0:ℝ) 1, kernel F a (x,t)

variable {U : Set E} {F : Two E} {a x : E}

omit [FiniteDimensional ℝ E] in
theorem smooth_kernel (hu : IsOpen U) (hs : StarConvex ℝ a U) (hf : Closed U F)
    (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (kernel F a) (x,t) := by
  have hc := hf.smooth.contDiffAt (hu.mem_nhds (hs.add_smul_sub_mem hx ht.1 ht.2))
  have he : ContDiffAt ℝ ∞ (fun p : E × ℝ => ray a p.1 p.2) (x,t) := by
    unfold ray
    fun_prop
  exact contDiffAt_snd.smul ((hc.comp (x,t) he).clm_apply (contDiffAt_fst.sub contDiffAt_const))

omit [FiniteDimensional ℝ E] in
theorem kernel_diff (hu : IsOpen U) (hs : StarConvex ℝ a U) (hf : Closed U F)
    (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (u v : E) :
    dx (kernel F a) (x,t) u v = t * (F (ray a x t) u v +
      t * fderiv ℝ F (ray a x t) u (x-a) v) := by
  have hc := hf.smooth.contDiffAt (hu.mem_nhds (hs.add_smul_sub_mem hx ht.1 ht.2))
  have hh := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
  have hr := (hh.const_smul t).const_add a
  have h := (((hc.differentiableAt (by simp)).hasFDerivAt.comp x hr).clm_apply hh).const_smul t
  have he := (dx_spec (smooth_kernel hu hs hf hx ht)).unique h
  rw [he]
  simp [ray,ContinuousLinearMap.flip_apply,mul_add]


omit [FiniteDimensional ℝ E] in
theorem endpoint_derivative (hu : IsOpen U) (hs : StarConvex ℝ a U) (hf : Closed U F)
    (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (u v : E) :
    HasDerivAt (fun s : ℝ => s^2 * F (ray a x s) u v)
      (dx (kernel F a) (x,t) u v - dx (kernel F a) (x,t) v u) t := by
  have hy : ray a x t ∈ U := hs.add_smul_sub_mem hx ht.1 ht.2
  have hc := (hf.smooth.contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp)
  have hr : HasDerivAt (ray a x) (x-a) t := by
    unfold ray
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-a)).const_add a
  have hd := ((hc.hasFDerivAt.comp_hasDerivAt t hr).clm_apply
    (hasDerivAt_const t u)).clm_apply (hasDerivAt_const t v)
  convert ((hasDerivAt_id' t).pow 2).mul hd using 1 <;> try rfl
  rw [kernel_diff hu hs hf hx ht,kernel_diff hu hs hf hx ht]
  simp only [Function.comp_apply,map_zero,Pi.pow_apply,add_zero,
    Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [hf.skew _ hy v u,← hf.cyclic _ hy u v (x-a)]
  ring

theorem radial_potential (hu : IsOpen U) (hs : StarConvex ℝ a U) (hf : Closed U F) :
    Potential U F (radial F a) := by
  have hk := fun y (hy : y ∈ U) t (ht : t ∈ Icc (0:ℝ) 1) => smooth_kernel hu hs hf hy ht
  refine ⟨smooth_integral hu isCompact_Icc hk,?_⟩
  intro x hx u v
  have hi : IntegrableOn (fun t => dx (kernel F a) (x,t)) (Icc 0 1) volume :=
    slice_int isCompact_Icc (fun t ht => dx_smooth (hk x hx t ht))
  have hj (u : E) : IntegrableOn (fun t => dx (kernel F a) (x,t) u) (Icc 0 1) volume :=
    slice_int (H := fun p => dx (kernel F a) p u) isCompact_Icc
      (fun t ht => (dx_smooth (hk x hx t ht)).clm_apply contDiffAt_const)
  have hl (u v : E) : IntegrableOn (fun t => dx (kernel F a) (x,t) u v) (Icc 0 1) volume :=
    slice_int (H := fun p => dx (kernel F a) p u v) isCompact_Icc
      (fun t ht => ((dx_smooth (hk x hx t ht)).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hd : fderiv ℝ (radial F a) x = ∫ t in Icc (0:ℝ) 1, dx (kernel F a) (x,t) :=
    (under_integral hu isCompact_Icc hk hx).fderiv
  rw [curl,hd,ContinuousLinearMap.integral_apply hi,ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (hj u),ContinuousLinearMap.integral_apply (hj v),
    ← integral_sub (hl u v) (hl v u),← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => s^2 * F (ray a x s) u v)
    (fun t ht => endpoint_derivative hu hs hf hx (by simpa using ht) u v)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ((hl u v).sub (hl v u)))]
  simp [ray]


end
end FromAxioms.MaxwellPotential
