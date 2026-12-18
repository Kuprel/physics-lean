import math.CHSHStability

/-!
# The singlet projection and the gap on its orthogonal complement
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


def singlet (u : H) : Bits H := pair (pair 0 (c • u)) (pair (-(c • u)) 0)

def aux (w : Bits H) : H := c • (w.fst.snd - w.snd.fst)

theorem singlet_norm (u : H) : ‖singlet u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [singlet,sq_pair,sq_pair,sq_pair,norm_neg,norm_zero,norm_smul,c_norm,mul_pow,r_sq]
  ring

theorem singlet_smul (k : ℂ) (u : H) : singlet (k • u) = k • singlet u := by
  apply ext <;> apply ext <;> simp [singlet] <;> module

theorem project (w : Bits H) :
    w - singlet (aux w) =
      pair (pair w.fst.fst (half • (w.fst.snd + w.snd.fst)))
        (pair (half • (w.fst.snd + w.snd.fst)) w.snd.snd) := by
  apply ext <;> apply ext <;>
    simp [aux,singlet,smul_smul,c_sq,half] <;> module

theorem gap (w : Bits H) :
    4 * ‖w - singlet (aux w)‖^2 ≤
      ‖zGate w + both zGate w‖^2 + ‖xGate w + both xGate w‖^2 := by
  have z : zGate w + both zGate w =
      pair (pair ((2:ℂ) • w.fst.fst) 0) (pair 0 (-((2:ℂ) • w.snd.snd))) := by
    apply ext <;> apply ext <;> simp [z_apply,both_apply] <;> module
  have x : xGate w + both xGate w =
      pair (pair (w.fst.snd + w.snd.fst) (w.fst.fst + w.snd.snd))
        (pair (w.fst.fst + w.snd.snd) (w.fst.snd + w.snd.fst)) := by
    apply ext <;> apply ext <;> simp [x_apply,both_apply,add_comm]
  rw [project,z,x]
  simp only [sq_pair,norm_zero,norm_neg,norm_smul,half_norm,Complex.norm_ofNat,mul_pow]
  nlinarith [sq_nonneg ‖w.fst.fst + w.snd.snd‖]

theorem distance {A B : Side H} {v : H} {δ : ℝ} (h : Separated A B) (hv : ‖v‖ = 1)
    (hq : 2*√2 - score A B v ≤ δ) :
    ‖extract A B v - singlet (aux (extract A B v))‖ ≤ 8 * error δ := by
  obtain ⟨hz,hx⟩ := stabilizers h hv hq
  have e : 0 ≤ error δ := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [gap (extract A B v),sq_nonneg (error δ),
    pow_le_pow_left₀ (norm_nonneg _) hz 2,pow_le_pow_left₀ (norm_nonneg _) hx 2]

theorem normalize_aux {v : H} (hv : ‖v‖ = 1) (x : H) :
    ∃ u : H, ‖u‖ = 1 ∧ x = (‖x‖:ℂ) • u := by
  by_cases hx : x = 0
  · exact ⟨v,hv,by simp [hx]⟩
  have p : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have q : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast p
  refine ⟨(‖x‖:ℂ)⁻¹ • x,?_,(smul_inv_smul₀ q x).symm⟩
  rw [norm_smul,norm_inv,norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ p]

theorem triangle {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by simpa [dist_eq_norm] using dist_triangle x y z

theorem normalized {v : H} (hv : ‖v‖ = 1) {w : Bits H} (hw : ‖w‖ = 1) :
    ∃ u : H, ‖u‖ = 1 ∧ ‖w - singlet u‖ ≤ 2 * ‖w - singlet (aux w)‖ := by
  obtain ⟨u,hu,e⟩ := normalize_aux hv (aux w)
  refine ⟨u,hu,(triangle w (singlet (aux w)) _).trans ?_⟩
  have d : ‖singlet (aux w) - singlet u‖ = |‖singlet (aux w)‖ - ‖w‖| := by
    rw [singlet_norm,hw]
    have k : (‖aux w‖:ℂ) • singlet u - singlet u =
        ((‖aux w‖:ℂ)-1) • singlet u := by module
    conv_lhs => rw [e,singlet_smul,k,norm_smul,singlet_norm,hu,
      mul_one,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
  rw [d,two_mul]
  apply add_le_add_right
  rw [norm_sub_rev]
  exact abs_norm_sub_norm_le _ _


end
end Theory.Rigidity
