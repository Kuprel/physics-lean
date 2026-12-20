import math.HeightSplit
import math.HeightPaths

/-!
# The two limiting amplitudes share their entire charge dependence
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {N k a b q : ℕ} [NeZero N]

def far (h : k ≤ N) (q : ℕ) : ℂ :=
  ⟪giant N (k-q) (by omega),particleVector N (erase q (solve N (physical N k h)))⟫_ℂ /
    (scale h [q]:ℂ)

def farPair (h : k ≤ N) (a b : ℕ) : ℂ :=
  ⟪giant N (k-(a+b)) (by omega),
    particleVector N (erase b (erase a (solve N (physical N k h))))⟫_ℂ /
    (scale h [a,b]:ℂ)

def gain (N a b : ℕ) [NeZero N] : ℂ :=
  (factor N a * factor N b / factor N (a+b)) *
    ((‖quantum N (a+b)‖:ℂ) / (‖quantum N a‖ * ‖quantum N b‖:ℂ))

theorem gain_ne (u : 2 ≤ a) (v : 2 ≤ b) (e : a+b ≤ N) : gain N a b ≠ 0 := by
  refine mul_ne_zero (div_ne_zero (mul_ne_zero (nonzero_factor N u) (nonzero_factor N v))
    (nonzero_factor N (by omega))) (div_ne_zero ?_ (mul_ne_zero ?_ ?_))
  · exact Complex.ofReal_ne_zero.mpr (light_positive (by omega) e).ne'
  · exact Complex.ofReal_ne_zero.mpr (light_positive u (by omega : a ≤ N)).ne'
  · exact Complex.ofReal_ne_zero.mpr (light_positive v (by omega : b ≤ N)).ne'

omit [NeZero N] in
theorem split_amplitude (h : k ≤ N) (d : a+b ≤ k) (u : 2 ≤ a) (v : 2 ≤ b) :
    amplitude N k a * amplitude N (k-a) b =
      (factor N a * factor N b / factor N (a+b)) * amplitude N k (a+b) := by
  have w : (N-k+1).ascFactorial (a+b) =
      (N-k+1).ascFactorial a * (N-(k-a)+1).ascFactorial b := by
    rw [show N-(k-a)+1 = N-k+1+a by omega,Nat.ascFactorial_mul_ascFactorial]
  have z (n j : ℕ) : amplitude N n j = factor N j * ((N-n+1:ℕ).ascFactorial j:ℂ) := rfl
  rw [z,z,z,w,Nat.cast_mul,← mul_assoc _ (factor N (a+b)),
    div_mul_cancel₀ _ (nonzero_factor N (by omega))]
  ring

theorem shares (h : k ≤ N) (d : a+b ≤ k) (u : 2 ≤ a) (v : 2 ≤ b) :
    farPair h a b = gain N a b * far h (a+b) := by
  rw [farPair,distant h d u v,inner_smul_right,split_amplitude h d u v,far,
    giant_drop h d (by omega),map_smul,inner_smul_right,gain,scale,scale]
  have e := Complex.ofReal_ne_zero.mpr (light_positive
    (by omega : 2 ≤ a+b) (d.trans h)).ne'
  simp only [List.sum_cons,List.sum_nil,add_zero,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,Complex.ofReal_mul,div_eq_mul_inv,mul_inv_rev]
  field_simp
  rfl

theorem far_eq (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    far h q = extremal N k q := by
  have a := (emission_vector h d (show 0 < q by omega))
  have b := (tendsto_const_nhds (x := giant N (k-q) (by omega))).inner (𝕜 := ℂ) a
  have t := (b.div_const (scale h [q]:ℂ))
  rw [far,giant_drop h d (by omega),map_smul]
  refine tendsto_nhds_unique t ((scan_limit N k q).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [← single h q hy,bulk]
  simp only [List.sum_cons,List.sum_nil,add_zero]
  rfl

end
end Theory.Giant.Sea.Height
