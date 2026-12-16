import FromAxioms.SpinorDifferential

/-!
# Compact cutoffs for the first-order operator

The bump is one near the origin and is dilated by n+1. Both the
packet and its Hamiltonian are eventually unchanged at each point.
The derivative of the bump has a uniform bound, giving L² domination.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

def bump : ContDiffBump (0 : X) := ⟨1,2,by norm_num,by norm_num⟩
def scale (n : ℕ) : ℝ := 1 / (n+1:ℝ)
def window (n : ℕ) (x : X) := bump (scale n • x)

theorem compact_window (n) : HasCompactSupport (window n) :=
  bump.hasCompactSupport.comp_smul (c := scale n) (by unfold scale; positivity)

theorem smooth_window (n) : ContDiff ℝ ∞ (window n) :=
  bump.contDiff.comp (f := fun x : X => scale n • x) (by fun_prop)

theorem compact_cut (φ : Packet) (n) : HasCompactSupport (fun x => window n x • φ x) :=
  (compact_window n).smul_right (f' := (φ : X → S))

def cut (φ : Packet) (n : ℕ) : Packet :=
  (compact_cut φ n).toSchwartzMap ((smooth_window n).smul (φ.smooth ⊤))

theorem cut_eq (φ : Packet) (n x) : cut φ n x = window n x • φ x := rfl

theorem shrinks (x : X) : ∀ᶠ n in atTop, window n =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
  have h : Tendsto (fun n => scale n • x) atTop (𝓝 0) := by
    simpa [scale] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr bump.eventuallyEq_one)] with n hn
  have hc : ContinuousAt (fun y => scale n • y) x := by fun_prop
  exact hc.eventually hn

theorem stable (φ : Packet) (x : X) :
    ∀ᶠ n in atTop, (cut φ n : X → S) =ᶠ[𝓝 x] φ := by
  filter_upwards [shrinks x] with n hn
  filter_upwards [hn] with y hy
  rw [cut_eq,hy,one_smul]

theorem stable_h (A : Coeff) (φ : Packet) (x : X) :
    ∀ᶠ n in atTop, h A (cut φ n) x = h A φ x := by
  filter_upwards [stable φ x] with n hn
  simp only [expression,hn.eq_of_nhds,hn.fderiv_eq]

theorem cut_le (φ : Packet) (n x) : ‖cut φ n x‖ ≤ ‖φ x‖ := by
  rw [cut_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ window n x from bump.nonneg)]
  exact mul_le_of_le_one_left (norm_nonneg _) bump.le_one

theorem gradient_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n x u, ‖fderiv ℝ (window n) x u‖ ≤ C * ‖u‖ := by
  obtain ⟨C,hC⟩ := (bump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((bump.contDiff (n := ⊤)).continuous_fderiv (by simp))
  have hc := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hc,fun n x u => ?_⟩
  have hd : HasFDerivAt (window n) _ x :=
    (((bump.contDiff (n := ⊤)).differentiable (by simp) (scale n • x)).hasFDerivAt.comp
      (f := fun y => scale n • y) x ((hasFDerivAt_id x).const_smul (scale n)))
  have hr : ‖scale n‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < scale n by unfold scale; positivity)]
    exact (div_le_one (by positivity : (0:ℝ) < n+1)).mpr (by simp)
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,_root_.smul_apply,ContinuousLinearMap.id_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hC _) ?_ (norm_nonneg _) hc)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hr


theorem commutator (A : Coeff) (φ : Packet) (n : ℕ) (x : X) :
    h A (cut φ n) x = window n x • h A φ x +
      ∑ i, (-I) • A.velocity i (fderiv ℝ (window n) x (basis i) • φ x) := by
  have hd : HasFDerivAt (cut φ n : X → S) _ x :=
    ((smooth_window n).differentiable (by simp) x).hasFDerivAt.smul
      (φ.differentiable x).hasFDerivAt
  rw [expression,expression,cut_eq,hd.fderiv,smul_add,Finset.smul_sum,add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,map_add,smul_add]
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul,smul_comm (window n x)]

theorem h_le (A : Coeff) : ∃ M : ℝ, ∀ φ : Packet, ∀ n x,
    ‖h A (cut φ n) x‖ ≤ ‖h A φ x‖ + M * ‖φ x‖ := by
  obtain ⟨C,hc,hC⟩ := gradient_bound
  refine ⟨∑ i, ‖A.velocity i‖ * (C * ‖basis i‖),fun φ n x => ?_⟩
  rw [commutator,Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (cut_le (h A φ) n x)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
  intro i _
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul,mul_assoc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC n x _) (norm_nonneg _)


end
end FromAxioms.DiracHamiltonian
