import Mathlib
import math.Irreducible

/-!
# Differentiating weak limits on a common test domain

The finite approximants need only satisfy each fixed scalar equation
eventually. Test once more against B(t)y to bound the change of the
right hand side locally in time, uniformly in the approximation.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric
open scoped InnerProductSpace

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → Module.End ℂ D} {M : ℝ}

/-- B acts on the test vector in the second argument of the inner product. -/
structure Law (B : ℝ → Module.End ℂ D) : Prop where
  skew : ∀ t u v, ⟪B t u,v⟫_ℂ + ⟪u,B t v⟫_ℂ = 0
  continuous : ∀ y, Continuous (fun t => (B t y).val)

def Tests (B : ℝ → Module.End ℂ D) (ψ : ℝ → H) (y : D) :=
  ∀ t, HasDerivAt (fun s => ⟪ψ s,y.val⟫_ℂ) ⟪ψ t,(B t y).val⟫_ℂ t

def Weak (B : ℝ → Module.End ℂ D) (ψ : ℝ → H) := ∀ y, Tests B ψ y

variable {ψ : ℝ → H} {y : D}

theorem lip (b : ∀ t, ‖ψ t‖ ≤ M) (p : Tests B ψ y) {C t u : ℝ} (m : 0 ≤ M)
    (a : u ∈ ball t 1) (h : ∀ s ∈ ball t 1, ‖(B s y).val‖ ≤ C) :
    ‖⟪ψ u,y.val⟫_ℂ - ⟪ψ t,y.val⟫_ℂ‖ ≤ M * C * ‖u-t‖ := by
  refine (convex_ball t 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (p s).hasDerivWithinAt) ?_ (mem_ball_self one_pos) a
  exact fun s e => (norm_inner_le_norm _ _).trans
    (mul_le_mul (b s) (h s e) (norm_nonneg _) m)

theorem difference (b : ∀ t, ‖ψ t‖ ≤ M) {t u : ℝ} (p : Tests B ψ (B t y))
    {C : ℝ} (m : 0 ≤ M) (a : u ∈ ball t 1)
    (h : ∀ s ∈ ball t 1, ‖(B s (B t y)).val‖ ≤ C) :
    ‖⟪ψ u,(B u y).val⟫_ℂ - ⟪ψ t,(B t y).val⟫_ℂ‖ ≤
      M * ‖(B u y).val - (B t y).val‖ + M*C*‖u-t‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪ψ u,(B t y).val⟫_ℂ _).trans
    (add_le_add ?_ (lip b p m a h))
  rw [← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))

theorem linear_error (p : Tests B ψ y) {t u δ ε : ℝ} (d : 0 < δ)
    (a : u ∈ ball t δ) (h : ∀ s ∈ ball t δ,
      ‖⟪ψ s,(B s y).val⟫_ℂ - ⟪ψ t,(B t y).val⟫_ℂ‖ ≤ ε) :
    ‖⟪ψ u,y.val⟫_ℂ - ⟪ψ t,y.val⟫_ℂ - (u-t) • ⟪ψ t,(B t y).val⟫_ℂ‖ ≤ ε*‖u-t‖ := by
  let q := ⟪ψ t,(B t y).val⟫_ℂ
  have f (s : ℝ) : HasDerivAt (fun w => ⟪ψ w,y.val⟫_ℂ - (w-t) • q)
      (⟪ψ s,(B s y).val⟫_ℂ - q) s := by
    simpa only [one_smul,Pi.sub_def] using (p s).sub (((hasDerivAt_id' s).sub_const t).smul_const q)
  have k := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (f s).hasDerivWithinAt) h (mem_ball_self d) a
  rw [sub_self,zero_smul,sub_zero,sub_right_comm] at k
  exact k

theorem pass {l : Filter J} [l.NeBot] {v : J → ℝ → H} (h : Law B)
    (m : 0 ≤ M) (b : ∀ i t, ‖v i t‖ ≤ M) (g : ∀ z, ∀ᶠ i in l, Tests B (v i) z)
    (a : ∀ t (w : H), Tendsto (fun i => ⟪v i t,w⟫_ℂ) l (𝓝 ⟪ψ t,w⟫_ℂ)) : Weak B ψ := by
  intro z t
  obtain ⟨C,c⟩ := (isCompact_closedBall t 1).exists_bound_of_continuousOn
    (h.continuous (B t z)).continuousOn
  have r : ∀ s ∈ ball t 1, ‖(B s (B t z)).val‖ ≤ C :=
    fun s e => c s (ball_subset_closedBall e)
  have p : Tendsto (fun u => M*‖(B u z).val - (B t z).val‖ + M*C*‖u-t‖) (𝓝 t) (𝓝 0) := by
    simpa using ((((h.continuous z).tendsto t).sub_const ((B t z).val)).norm.const_mul M).add
      (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 t) (𝓝 t)).sub_const t).norm.const_mul (M*C))
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε e
  obtain ⟨δ,d,q⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds t one_pos) (p.eventually (gt_mem_nhds e)))
  filter_upwards [ball_mem_nhds t d] with u hu
  apply le_of_tendsto (((a u z.val).sub (a t z.val)).sub
    ((a t (B t z).val).const_smul (u-t))).norm
  filter_upwards [g z,g (B t z)] with i hi hj
  exact linear_error hi d hu fun s hs =>
    (difference (b i) hj m (q hs).1 r).trans (q hs).2.le

end
end Theory.Galerkin
