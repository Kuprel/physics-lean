import FromAxioms.SpacelikeCap

/-!
# Domain of dependence of the free Dirac equation

The flux density on a spacelike graph is positive wherever the spinor
is nonzero. The cap argument uses only C¹ regularity, with no decay
condition at spatial infinity. It works both forwards and backwards.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

theorem surface_eq (ψ : Field) (g : X → ℝ) (x : X) :
    surface ψ g 1 x = density (ψ (g x,x)) - fderiv ℝ g x (flow (ψ (g x,x))) := by
  have hb (v : X) : v = ∑ i, v i • basis i := by
    ext i
    simp [basis,Pi.single_apply]
  simp only [surface,stepTo,rho,one_mul]
  congr 1
  rw [hb (flow _),map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

theorem surface_lower (ψ : Field) (g : X → ℝ) (x : X) :
    (1 - ‖fderiv ℝ g x‖) * density (ψ (g x,x)) ≤ surface ψ g 1 x := by
  rw [surface_eq,sub_mul,one_mul]
  apply sub_le_sub_left
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ g x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (causal _) (norm_nonneg _))

theorem surface_nonnegative (ψ : Field) {g : X → ℝ} (hs : Spacelike g) :
    0 ≤ surface ψ g 1 :=
  fun x => (mul_nonneg (sub_nonneg.mpr (hs x).le) (sq_nonneg _)).trans (surface_lower ψ g x)

theorem local_zero {K : Set X} (hk : IsCompact K) {F : X → ℝ} (hc : Continuous F)
    (hp : 0 ≤ F) (hi : (∫ x in K, F x) = 0) {x : X} (hx : K ∈ 𝓝 x) : F x = 0 := by
  by_contra h
  have ht : 0 < ∫ y in K, F y := by
    rw [integral_pos_iff_support_of_nonneg hp (hc.continuousOn.integrableOn_compact hk),
      Measure.restrict_apply' hk.measurableSet]
    exact Measure.measure_pos_of_mem_nhds _ (inter_mem (hc.isOpen_support.mem_nhds h) hx)
  exact (ne_of_gt ht) hi

namespace Solution
variable {m : ℝ} {ψ φ : Field} (h : Solution m ψ)
include h

theorem finite_speed {c : X} {t R : ℝ} (ht : |t| < R)
    (hz : ∀ x ∈ Metric.closedBall c R, ψ (0,x) = 0) : ψ (t,c) = 0 := by
  obtain ⟨g,hg,hs,he,hk⟩ := cap c ht
  have hK := isCompact_closedBall c R
  have hi := h.graph_flux hg hK (fun _ _ i x hx => by simp [swept,hk x hx])
  have hi0 : (∫ x in Metric.closedBall c R, rho ψ (0,x)) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem hK.measurableSet).mono fun x hx => by
      simp [rho,density,hz x hx])
  have h0 := local_zero hK (h.surface_cont hg 1) (surface_nonnegative ψ hs) (hi.trans hi0)
    (Metric.closedBall_mem_nhds c (lt_of_le_of_lt (abs_nonneg t) ht))
  have hl := surface_lower ψ g c
  rw [h0,he] at hl
  by_contra hn
  exact (not_lt_of_ge hl) (mul_pos (sub_pos.mpr (hs c)) (pow_pos (norm_pos_iff.mpr hn) 2))
end Solution


namespace Solution
variable {m : ℝ} {ψ φ : Field} (h : Solution m ψ)
include h

theorem sub (k : Solution m φ) : Solution m (ψ - φ) := by
  refine ⟨h.regular.sub k.regular,fun p => ?_⟩
  rw [fderiv_sub (h.regular.differentiable one_ne_zero p)
    (k.regular.differentiable one_ne_zero p)]
  simp only [_root_.sub_apply,Pi.sub_apply,h.pde,k.pde,map_sub,smul_sub,Finset.sum_sub_distrib]
  abel

theorem domain_of_dependence (k : Solution m φ) {c : X} {t R : ℝ} (ht : |t| < R)
    (he : ∀ x ∈ Metric.closedBall c R, ψ (0,x) = φ (0,x)) : ψ (t,c) = φ (t,c) :=
  sub_eq_zero.mp ((h.sub k).finite_speed ht fun x hx => sub_eq_zero.mpr (he x hx))

theorem unique (k : Solution m φ) (he : ∀ x, ψ (0,x) = φ (0,x)) : ψ = φ := by
  funext ⟨t,x⟩
  exact h.domain_of_dependence k (R := |t|+1) (by linarith) (fun y _ => he y)

theorem exterior {R : ℝ} (hi : ∀ x, R < ‖x‖ → ψ (0,x) = 0)
    {x : X} {t : ℝ} (hx : R + |t| < ‖x‖) : ψ (t,x) = 0 := by
  obtain ⟨r,ht,hr⟩ := exists_between (show |t| < ‖x‖ - R by linarith)
  apply h.finite_speed ht
  intro y hy
  apply hi
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hy
  linarith [norm_sub_norm_le x y]
end Solution


end
end FromAxioms.DiracHamiltonian
