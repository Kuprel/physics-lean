import FromAxioms.SheetKernel

/-!
# Chiral stress by point splitting

In affine coordinate x use −iℏ(∂₁−∂₂)/2 on the subtracted two-point
kernel. Equivalently take the imaginary part at (x+t/2,x−t/2), divide
by t and multiply by ℏ. We prove the limit exists. In fact the
numerator vanishes near every point of the closed slab in each message.
-/
namespace FromAxioms.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

theorem reflected (D : Setup) (x : ℝ) :
    wave (lower D.g) x = conj (wave (upper D.g) x) := by
  simp only [wave,fourierInv_eq',smul_eq_mul,← integral_conj]
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  have ha : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [ha] with ξ hξ
  have he : lower D.g (-ξ) = conj (upper D.g ξ) := by
    rcases lt_or_gt_of_ne hξ with h|h
    · simp [upper,lower,h.not_gt,not_le.mpr (neg_pos.mpr h)]
    · simp [upper,lower,h,h.le,spectrum_sym]
  rw [he,inner_neg_left,mul_neg,Complex.ofReal_neg,map_mul,← Complex.exp_conj,
    map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg,neg_mul]

theorem phase (D : Setup) (b : Bool) {x : ℝ} (hx : x ∉ tsupport D.g) :
    conj (wave (packet D b) x) = -wave (packet D b) x := by
  cases b
  · change conj (wave (lower D.g) x) = -wave (lower D.g) x
    rw [reflected,starRingEnd_self_apply,← reflected,D.cancel hx,neg_neg]
  · exact (reflected D x).symm.trans (D.cancel hx)

theorem real_kernel (D : Setup) (b : Bool) {x y : ℝ} (hx : x ∉ tsupport D.g)
    (hy : y ∉ tsupport D.g) : (kernel D b x y).im = 0 := by
  have hc : conj (coefficient D b) = coefficient D b := by
    cases b <;> simp [coefficient,orientation]
  apply Complex.conj_eq_iff_im.mp
  rw [kernel,map_mul,map_mul,hc,starRingEnd_self_apply,phase D b hx,phase D b hy]
  ring

def split (ℏ : ℝ) (K : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  ℏ * (K (x+t/2) (x-t/2)).im / t

def stress (ℏ : ℝ) (K : ℝ → ℝ → ℂ) (x : ℝ) : ℝ :=
  limUnder (𝓝[≠] 0) (split ℏ K x)

theorem split_zero (D : Setup) (ℏ : ℝ) {x : ℝ} (hx : x ∈ Icc D.a D.b)
    {K : ℝ → ℝ → ℂ} (hK : ∀ y ∉ tsupport D.g, ∀ z ∉ tsupport D.g, (K y z).im = 0) :
    Tendsto (split ℏ K x) (𝓝[≠] 0) (𝓝 0) := by
  have hU := (isClosed_tsupport D.g).isOpen_compl.mem_nhds (D.away hx)
  have h₁ : Tendsto (fun t : ℝ => x+t/2) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t/2) by fun_prop).continuousWithinAt
      (x := 0) (s := {(0:ℝ)}ᶜ) |>.tendsto
  have h₂ : Tendsto (fun t : ℝ => x-t/2) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x-t/2) by fun_prop).continuousWithinAt
      (x := 0) (s := {(0:ℝ)}ᶜ) |>.tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [h₁ hU,h₂ hU] with t ht ht'
  rw [split,hK _ ht _ ht',mul_zero,zero_div]

theorem stress_zero (D : Setup) (ℏ : ℝ) {x : ℝ} (hx : x ∈ Icc D.a D.b) :
    Tendsto (split ℏ (meanKernel D) x) (𝓝[≠] 0) (𝓝 0) ∧
    ∀ b, Tendsto (split ℏ (kernel D b) x) (𝓝[≠] 0) (𝓝 0) := by
  exact ⟨split_zero D ℏ hx (fun _ hy _ hz => by rw [cancellation D hy hz,Complex.zero_im]),
    fun b => split_zero D ℏ hx (fun _ hy _ hz => real_kernel D b hy hz)⟩


end
end FromAxioms.NullFermion
