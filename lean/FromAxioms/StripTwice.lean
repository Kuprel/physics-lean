import FromAxioms.StripSeparation

/-!
# Two successive strip averages

The four corner terms are the three matrix coefficients of a double
resolvent, with the middle coefficient occurring twice.
-/
namespace FromAxioms.StripIntegral
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

def scale (θ : ℝ) := Real.exp (θ/2)

theorem scale_pos (θ : ℝ) : 0 < scale θ := Real.exp_pos _

def edges (k : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (k:ℂ)*F (1/2 + z) + (k:ℂ)⁻¹*F (-(1/2) + z)

structure Band (F : ℂ → ℂ) (r : ℝ) : Prop where
  diff : Differentiable ℂ F
  bound : ∃ C : ℝ, ∀ z : ℂ, |z.re| ≤ r → ‖F z‖ ≤ C

variable {F : ℂ → ℂ} {r : ℝ}

theorem Band.shift (d : Band F r) (s : ℝ) : Band (fun z => F (z + axis s)) r := by
  obtain ⟨C,hC⟩ := d.bound
  exact ⟨d.diff.comp (differentiable_id.add (differentiable_const _)),C,
    fun z h => hC _ (by simpa [axis] using h)⟩

theorem Band.edges (d : Band F 1) (k : ℝ) : Band (edges k F) (1/2) := by
  obtain ⟨C,hC⟩ := d.bound
  refine ⟨?_,‖(k:ℂ)‖ * C + ‖(k:ℂ)⁻¹‖ * C,fun z hz => ?_⟩
  · unfold StripIntegral.edges
    have e := d.diff
    fun_prop
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
    rw [abs_le] at hz ⊢
    norm_num
    constructor <;> linarith [hz.1,hz.2]
  refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
  rw [abs_le] at hz ⊢
  norm_num
  constructor <;> linarith [hz.1,hz.2]

theorem smooth_one {C : ℝ} (d : Smooth F) (hC : ∀ z ∈ closedMiddle, ‖F z‖ ≤ C) (θ : ℝ) :
    sample θ (fun t => edges (scale θ) F (axis t)) = mass * F 0 := by
  have h₁ : Bounded (fun t => F (1/2 + axis t)) :=
    ⟨d.cont.comp_continuous (by unfold axis; fun_prop)
      (fun t => by norm_num [closedMiddle,axis]),C,fun t => hC _ (by norm_num [closedMiddle,axis])⟩
  have h₂ : Bounded (fun t => F (-(1/2) + axis t)) :=
    ⟨d.cont.comp_continuous (by unfold axis; fun_prop)
      (fun t => by norm_num [closedMiddle,axis]),C,fun t => hC _ (by norm_num [closedMiddle,axis])⟩
  let G := fun z : ℂ => exp (θ*z) * F z
  have diff : Differentiable ℂ (fun z : ℂ => exp (θ*z)) := by fun_prop
  have dg : Smooth G :=
    ⟨diff.differentiableOn.mul d.diff,diff.continuous.continuousOn.mul d.cont⟩
  have bg (z : ℂ) (hz : |z.re| ≤ 1/2) : ‖G z‖ ≤ Real.exp (|θ| * (1/2))*C := by
    unfold G
    rw [norm_mul,norm_exp,re_ofReal_mul]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hC z hz) (norm_nonneg _) (Real.exp_pos _).le
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have rp (t : ℝ) : w t * G (1/2 + axis t) =
      kernel θ t * ((scale θ : ℂ) * F (1/2 + axis t)) := by
    simp only [G,kernel,scale,ofReal_exp,ofReal_div,ofReal_ofNat,mul_add,
      mul_one_div,exp_add]
    ring
  have rm (t : ℝ) : w t * G (-(1/2) + axis t) =
      kernel θ t * ((scale θ : ℂ)⁻¹ * F (-(1/2) + axis t)) := by
    simp only [G,kernel,scale,ofReal_exp,ofReal_div,ofReal_ofNat,mul_add,
      mul_neg,mul_one_div,exp_add,exp_neg]
    ring
  have e := midpoint dg bg
  simp only [rp,rm,show G 0 = F 0 by simp [G]] at e
  unfold edges
  rw [sample_add θ (h₁.mul _) (h₂.mul _)]
  exact e

theorem one (d : Band F (1/2)) (θ : ℝ) :
    sample θ (fun t => edges (scale θ) F (axis t)) = mass * F 0 := by
  obtain ⟨C,hC⟩ := d.bound
  exact smooth_one (.of_diff d.diff) hC θ

theorem two (d : Band F 1) (θ φ : ℝ) :
    sample θ (mean φ (fun t => edges (scale φ) (edges (scale θ) F) (axis t))) =
      mass * (mass * F 0) := by
  have e : mean φ (fun t => edges (scale φ) (edges (scale θ) F) (axis t)) =
      fun s => mass * edges (scale θ) F (axis s) := by
    funext s
    have h := one ((d.edges (scale θ)).shift s) φ
    simp only [zero_add] at h
    refine Eq.trans ?_ h
    apply congrArg (sample φ)
    funext t
    simp only [show axis (s+t) = axis t + axis s by simp [axis,add_mul,add_comm],
      edges,add_assoc]
  have b : Band F (1/2) := by
    obtain ⟨C,hC⟩ := d.bound
    exact ⟨d.diff,C,fun z hz => hC z (hz.trans (by norm_num))⟩
  rw [e,sample_mul,one b θ]

theorem corners (F : ℂ → ℂ) (k l : ℝ) (z : ℂ) :
    edges k (edges l F) z =
      (k:ℂ)*((l:ℂ)*F (1+z)+(l:ℂ)⁻¹*F z) +
      (k:ℂ)⁻¹*((l:ℂ)*F z+(l:ℂ)⁻¹*F (-1+z)) := by
  unfold edges
  rw [show (1/2 : ℂ)+(1/2+z) = 1+z by ring,
    show (-(1/2) : ℂ)+(1/2+z) = z by ring,
    show (1/2 : ℂ)+(-(1/2)+z) = z by ring,
    show (-(1/2) : ℂ)+(-(1/2)+z) = -1+z by ring]

end
end FromAxioms.StripIntegral
