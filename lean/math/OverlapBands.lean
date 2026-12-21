import math.OverlapBandCells
import math.OverlapSpectral

/-!
# Forcing a spectral value in an open interval

The table is shared across all readings, including readings taken
at different orders. Its dimension is the Hilbert space dimension.
Negative exponents at zero use Lean's real power convention. For
Petz readings of order above one, impose the usual support inclusion.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

structure Spectrum (ι : Type*) [Fintype ι] (F : ℝ → ℝ) where
  P : ι → ℝ
  Q : ι → ℝ
  W : ι → ι → ℝ
  lo : ∀ i, 0 ≤ P i
  hi : ∀ i, P i ≤ 1
  nn : ∀ j, 0 ≤ Q j
  total : ∑ j, Q j = 1
  nz : ∀ i j, 0 ≤ W i j
  col : ∀ j, ∑ i, W i j = 1
  mass : ∑ j, ∑ i, W i j * P i = 1
  reads : ∀ s, F s = ∑ j, ∑ i, W i j * sample s (P i) (Q j)

variable {ι : Type*} [Fintype ι] {F : ℝ → ℝ}
variable {a b c θ p q t H X : ℝ}

theorem side (m : a < b) (n : b < c) (z : b < 1) (l : c ≤ 1) (s : b ≠ 0)
    (x : 0 < X) (h : 0 < H) (g : 0 ≤ t) (u : 0 ≤ p) (w : p ≤ 1) (v : 0 ≤ q)
    (k : q ≤ t ∨ H ≤ q) (e : θ = (1-b)/(1-a)) :
    sample b p q ≤ θ*X^(a-b)*sample a p q + (1-θ)*X^(1-b)*t +
      (1/H)^(c-b)*sample c p q := by
  rcases k with y|y
  · exact (low m z s x u v y e).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sample_nn _ u v)))
  have j : 0 < 1-a := sub_pos.mpr (m.trans z)
  have i : 0 ≤ θ := by rw [e]; exact (div_pos (sub_pos.mpr z) j).le
  have r : 0 ≤ 1-θ := sub_nonneg.mpr (by rw [e]; exact (div_le_one j).mpr (by linarith))
  have o := sample_nn a u v
  exact (high n l h u w y).trans (le_add_of_nonneg_left (by positivity))

theorem force (D : Spectrum ι F) (m : a < b) (n : b < c) (z : b < 1) (l : c ≤ 1) (s : b ≠ 0)
    (x : 0 < X) (h : 0 < H) (g : 0 ≤ t) (e : θ = (1-b)/(1-a))
    (k : θ*X^(a-b)*F a+(1-θ)*X^(1-b)*(Fintype.card ι*t)+(1/H)^(c-b)*F c < F b) :
    ∃ j, t < D.Q j ∧ D.Q j < H := by
  by_contra! o
  have r (j) : D.Q j ≤ t ∨ H ≤ D.Q j := or_iff_not_imp_left.mpr fun d => o j (not_le.mp d)
  let C := (1-θ)*X^(1-b)*t
  have y : (1-θ)*X^(1-b)*(Fintype.card ι*t) = ∑ j, ∑ i, D.W i j * C := by
    simp only [← sum_mul,D.col,one_mul,sum_const,card_univ,nsmul_eq_mul,C]
    ring
  apply k.not_ge
  rw [y,D.reads a,D.reads b,D.reads c,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have u := side m n z l s x h g (D.lo i) (D.hi i) (D.nn j) (r j) e
  have v := mul_le_mul_of_nonneg_left u (D.nz i j)
  rw [mul_add,mul_add,mul_left_comm _ (θ*X^(a-b)),
    mul_left_comm _ ((1/H)^(c-b))] at v
  exact v

open Matrix RenyiRange
open scoped ComplexOrder MatrixOrder

theorem spectrum [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    Nonempty (Spectrum ι (fun s => petz ρ σ (1-s))) := by
  obtain ⟨P,Q,W,h,k,r,s,n,c,d⟩ := eig_sum p q t u
  have l (i) : P i ≤ 1 := (single_le_sum (f:=P) (fun j _ => h j) (mem_univ i)).trans_eq r
  refine ⟨⟨P,Q,W,h,l,k,s,n,c,?_,fun a => ?_⟩⟩
  · have e := d id (fun _ => 1)
    rw [cfc_id ℝ ρ p.isHermitian.isSelfAdjoint,cfc_const_one ℝ σ,Matrix.mul_one,t] at e
    simpa only [id_eq,mul_one,Complex.one_re] using e.symm
  rw [petz,power,power,sub_sub_cancel,d]
  rfl

end
end Theory.OverlapDimension.Bands
