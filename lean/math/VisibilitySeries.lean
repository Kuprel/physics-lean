import Mathlib
import math.Irreducible

/-!
# Determinants and convergence in the Werner visibility series

The finite algebra and the passage to an infinite series are independent of
the spherical argument. The application requires a two-sided estimate for
each moment matrix, established in the accompanying mathematical note.
-/
namespace Theory.VisibilitySeries
open Matrix Filter Topology
noncomputable section

/-- The least mean square of a polynomial normalized to have first
coefficient one, expressed as a ratio of determinants of Gram matrices. -/
theorem det_min {n : ℕ} {H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (h : H.PosDef) :
    IsLeast {s : ℝ | ∃ c : Fin (n+1) → ℝ, c 0 = 1 ∧ c ⬝ᵥ H *ᵥ c = s}
      (H.det / (H.submatrix Fin.succ Fin.succ).det) := by
  let u : Fin (n+1) → ℝ := Pi.single 0 1
  let t := (H⁻¹ 0 0)⁻¹
  have ht : H.det / (H.submatrix Fin.succ Fin.succ).det = t := by
    unfold t
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
        Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [div_eq_mul_inv, mul_comm]
  rw [ht]
  let v := t • (H⁻¹ *ᵥ u)
  have hv : v 0 = 1 := by
    have hp : 0 < H⁻¹ 0 0 := h.inv.diag_pos
    simp [v, u, t, hp.ne']
  have hm : H *ᵥ v = t • u := by
    rw [show v = t • (H⁻¹ *ᵥ u) from rfl, mulVec_smul, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), one_mulVec]
  have he (w : Fin (n+1) → ℝ) (hw : w 0 = 1) : w ⬝ᵥ H *ᵥ v = t := by
    rw [hm, dotProduct_smul, smul_eq_mul, show u = Pi.single 0 1 from rfl,
      dotProduct_single, hw, one_mul, mul_one]
  refine ⟨⟨v, hv, he v hv⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have hs : Hᵀ = H := by simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have hs' : v ⬝ᵥ H *ᵥ c = c ⬝ᵥ H *ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  have hq := h.posSemidef.dotProduct_mulVec_nonneg (c-v)
  rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hs', he c hc, he v hv] at hq
  linarith

def gamma (d : ℝ) := d * (d+3) / (d^2+3*d+3)

/-- Reciprocal mass of a sign tuple times the dimension of the space of
homogeneous polynomials of degree 2k in d real variables, k = 4 d^5. -/
def loss (d : ℕ) : ℕ := 2^(2*(d+1)^2*d) * (8*d^5 + (d-1)).choose (d-1)

theorem loss_bits {d : ℕ} (hd : 0 < d) : loss d ≤ 2^(8*d^3) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h₁ : a+1 ≤ 2^a := Nat.lt_two_pow_self
  have h₂ : 8*(a+1)^5 + a ≤ 2^(5*(a+1)) := by
    calc
      _ ≤ 32*(a+1)^5 := by
        have ht : (a+1)^1 ≤ (a+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
        simp only [pow_one] at ht
        omega
      _ ≤ 32*(2^a)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 5)
      _ = _ := by rw [← pow_mul, show 5*(a+1) = 5+a*5 by ring, pow_add]; norm_num
  have h₃ : 2*(a+1+1)^2*(a+1) + 5*(a+1)*a ≤ 8*(a+1)^3 := by
    rw [show 8*(a+1)^3 = 2*(a+1+1)^2*(a+1) + 5*(a+1)*a + 3*a*(a+1)*(2*a+1) by ring]
    exact Nat.le_add_right _ _
  unfold loss
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  refine (Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ a).trans (Nat.pow_le_pow_left h₂ a))).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h₃

theorem loss_bound {d : ℕ} (hd : 0 < d) :
    (loss d : ℝ) ≤ (1+1/(d:ℝ)^2)^(8*d^5) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h : (2:ℝ) ≤ (1+1/(d:ℝ)^2)^(d^2) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [show (0:ℝ) ≤ 1/(d:ℝ)^2 by positivity]) _)
    rw [Nat.cast_pow]
    field_simp
    linarith
  calc
    _ ≤ (2:ℝ)^(8*d^3) := by exact_mod_cast loss_bits hd
    _ ≤ ((1+1/(d:ℝ)^2)^(d^2))^(8*d^3) := pow_le_pow_left₀ (by norm_num) h _
    _ = _ := by rw [← pow_mul, show d^2*(8*d^3)=8*d^5 by ring]

/-- The input inequalities concern *one* test polynomial of small norm,
a norm bound for *all* normalized polynomials, and a two-sided geometric
bound on the axial radius. The determinant identity eliminates the tests. -/
theorem enclose_det {d n : ℕ} (hd : 0 < d)
    {H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hH : H.PosDef)
    {b r v : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (root : b^(8*d^5) = H.det / (H.submatrix Fin.succ Fin.succ).det)
    (witness : ∃ c : Fin (n+1) → ℝ, c 0 = 1 ∧ c ⬝ᵥ H *ᵥ c ≤ r^(8*d^5))
    (eval : ∀ c : Fin (n+1) → ℝ, c 0 = 1 → r^(8*d^5) ≤ (loss d : ℝ) * (c ⬝ᵥ H *ᵥ c))
    (lo : gamma d ^ 2 * r ≤ v) (hi : v ≤ r) :
    gamma d ^ 2 * b ≤ v ∧ v ≤ (1+1/(d:ℝ)^2)*b := by
  have hm := det_min hH
  rw [← root] at hm
  obtain ⟨w,hw,hq⟩ := witness
  have br : b ≤ r := le_of_pow_le_pow_left₀ (by positivity) hr
    (le_trans (hm.2 ⟨w,hw,rfl⟩) hq)
  refine ⟨(mul_le_mul_of_nonneg_left br (sq_nonneg _)).trans lo, hi.trans ?_⟩
  obtain ⟨c,hc,he⟩ := hm.1
  have hh := eval c hc
  rw [he] at hh
  apply le_of_pow_le_pow_left₀ (n := 8*d^5) (by positivity) (by positivity)
  rw [mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_right (loss_bound hd) (by positivity))

def factor (d : ℝ) := d^2 / (d^2+3)

def lower (d : ℝ) := factor d * gamma d ^ 2 * (d^2 / (d^2+1))

def term (d b : ℝ) := factor d * (gamma d ^ 2 * b)

/-- A shift by one makes all the coefficients in the numerator positive. -/
theorem double {d : ℝ} (hd : 1 ≤ d) : factor d < lower (2*d) := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hd
  unfold lower factor gamma
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

theorem accuracy {d : ℝ} (hd : 0 < d) : 1-10/d^2 ≤ lower d := by
  unfold lower factor gamma
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem bracket {d b v : ℝ} (hd : 0 < d)
    (a : gamma d ^ 2 * b ≤ v) (z : v ≤ (1+1/d^2) * b) :
    lower d * v ≤ term d b ∧ term d b ≤ factor d * v := by
  have hf : 0 ≤ factor d := by unfold factor; positivity
  have h : d^2 / (d^2+1) * v ≤ b := by
    field_simp at z ⊢
    linarith
  unfold lower term
  rw [mul_assoc (factor d * gamma d ^ 2), mul_assoc (factor d)]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hf,
    mul_le_mul_of_nonneg_left a hf⟩


/-- The analytic estimates are needed only for d = 2^j.
Here b j denotes the determinant root at that degree. -/
def Encloses (b : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ j : ℕ, gamma (2^j) ^ 2 * b j ≤ v ∧ v ≤ (1+1/(2^j)^2) * b j

def partialValue (b : ℕ → ℝ) (j : ℕ) := term (2^j) (b j)

theorem increasing {b : ℕ → ℝ} {v : ℝ} (hv : 0 < v) (hb : Encloses b v)
    (j : ℕ) : partialValue b j < partialValue b (j+1) := by
  have h := (bracket (by positivity) (hb j).1 (hb j).2).2
  have h' := (bracket (by positivity) (hb (j+1)).1 (hb (j+1)).2).1
  refine h.trans_lt (lt_of_lt_of_le ?_ h')
  rw [pow_succ']
  exact mul_lt_mul_of_pos_right (double (one_le_pow₀ (by norm_num))) hv

theorem remainder {b : ℕ → ℝ} {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hb : Encloses b v) (j : ℕ) :
    0 ≤ v - partialValue b j ∧ v - partialValue b j ≤ 10 * (1/4 : ℝ)^j := by
  obtain ⟨hl,hu⟩ := bracket (by positivity) (hb j).1 (hb j).2
  have h₁ : factor (2^j) ≤ 1 := by
    unfold factor
    exact (div_le_one (by positivity)).mpr (by linarith)
  constructor
  · exact sub_nonneg.mpr (hu.trans (mul_le_of_le_one_left hv h₁))
  · have h₂ := (mul_le_mul_of_nonneg_right (accuracy (d := 2^j) (by positivity)) hv).trans hl
    have h₃ := mul_le_of_le_one_right (show (0:ℝ) ≤ 10/(2^j)^2 by positivity) hv'
    rw [div_pow, one_pow, ← show (2:ℝ)^2 = 4 by norm_num, ← pow_mul, Nat.mul_comm 2,
      pow_mul]
    unfold partialValue
    rw [← mul_div_assoc, mul_one]
    linarith only [h₂, h₃]

theorem converges {b : ℕ → ℝ} {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    (hb : Encloses b v) :
    HasSum (fun j => partialValue b (j+1) - partialValue b j) (v - partialValue b 0) := by
  have hz : Tendsto (fun j : ℕ => 10 * (1/4 : ℝ)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).const_mul 10
  have he : Tendsto (fun j => v - partialValue b j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun j => (remainder hv.le hv' hb j).1) (fun j => (remainder hv.le hv' hb j).2)
  have hl : Tendsto (partialValue b) atTop (𝓝 v) := by
    simpa using he.const_sub v
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sub_nonneg.mpr (increasing hv hb j).le)]
  simp_rw [Finset.sum_range_sub]
  exact hl.sub_const _

theorem series {b : ℕ → ℝ} {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hb : Encloses b v) :
    v = partialValue b 0 + ∑' j, (partialValue b (j+1) - partialValue b j) := by
  rw [(converges hv hv' hb).tsum_eq, add_sub_cancel]

end
end Theory.VisibilitySeries
