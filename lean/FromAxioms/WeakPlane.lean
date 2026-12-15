import FromAxioms.WeakFrames

/-!
# The conserved quadratic symbol on a time-space plane

Use only the tensor transformation law, symmetry of the output and
conservation. Reflections kill the transverse mixed entries. The
longitudinal block and both transverse entries are fixed by two numbers.
-/
namespace FromAxioms.WeakField
noncomputable section
open Matrix Forces VariationalResponse

def Covariant (K : Symbol) : Prop :=
  ∀ (L : Frame), Wigner.IsFrame L → ∀ k h, K (L *ᵥ k) (push L h) = push L (K k h)

def Transverse (K : Symbol) : Prop :=
  ∀ k h, Sym h → ∀ j, divergence k (K k h) j = 0

def Symmetric (K : Symbol) : Prop := ∀ k h, Sym h → Sym (K k h)

structure Quadratic (K : Symbol) : Prop where
  degree : ∃ B : Vec →L[ℝ] Vec →L[ℝ] Op, ∀ k, K k = B k k
  frames : Covariant K
  symm : Symmetric K
  ward : Transverse K

theorem push_mul (L : Frame) (h : Field) (i j : Fin 4) :
    push L h i j = (L *ᵥ (fun p => (L *ᵥ h p) j)) i := by
  simp [push_entry, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem push_swap (r s : Fin 4) (h : Field) (i j : Fin 4) :
    push (swap ℝ r s) h i j = h (Equiv.swap r s i) (Equiv.swap r s j) := by
  simp [push_mul, swap_mulVec]

theorem swap_frame (r s : Fin 4) (he : sgn r = sgn s) :
    Wigner.IsFrame (swap ℝ r s) := by
  have ht (i : Fin 4) : sgn (Equiv.swap r s i) = sgn i := by
    by_cases hi : i = r
    · simp [hi, he]
    by_cases hj : i = s
    · simp [hj, he]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  ext i j
  rw [show (swap ℝ r s)ᵀ * Gauge.metric * swap ℝ r s =
        ((swap ℝ r s)ᵀ * Gauge.metric * ((swap ℝ r s)ᵀ)ᵀ) by rw [transpose_transpose]]
  have hf (L : Frame) : (L * Gauge.metric * Lᵀ) i j = push L eta i j := by
    rw [push_entry, Matrix.mul_apply, Finset.sum_comm]
    simp only [Matrix.mul_apply, transpose_apply, eta_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hf]
  rw [transpose_swap, push_swap, ← eta_eq]
  simp [eta, ht]

def flip (r i : Fin 4) : ℝ := if i = r then -1 else 1

theorem flip_frame (r : Fin 4) : Wigner.IsFrame (diagonal (flip r)) := by
  rw [Wigner.IsFrame, Wigner.metric_eq_diagonal, diagonal_transpose,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  unfold flip
  split <;> ring

def axis (K : Symbol) (t s : ℝ) := K (plane t s) (dyad time)

variable {K : Symbol} (H : Quadratic K)
include H

theorem axis_flip (r : Fin 4) (hr : r ≠ 0) (t s : ℝ) (i j : Fin 4) :
    axis K t (flip r 1 * s) i j = flip r i * (flip r j * axis K t s i j) := by
  have he (u v : ℝ) : diagonal (flip r) *ᵥ plane u v = plane u (flip r 1 * v) := by
    funext l
    fin_cases l <;> simp [mulVec_diagonal, plane, flip, Ne.symm hr, vec4_2, vec4_3]
  have hv := H.frames _ (flip_frame r) (plane t s) (dyad time)
  rw [push_dyad, time, he, he, mul_zero] at hv
  rw [axis, time, hv, push_mul, mulVec_diagonal, mulVec_diagonal]
  rfl

theorem axis_swap (r s : Fin 4) (he : sgn r = sgn s)
    (hu : time ∘ Equiv.swap r s = time) (t v : ℝ)
    (hk : plane t v ∘ Equiv.swap r s = plane t v) :
    axis K t v r r = axis K t v s s := by
  have hv := H.frames _ (swap_frame r s he) (plane t v) (dyad time)
  rw [push_dyad, swap_mulVec, hk, swap_mulVec, hu] at hv
  conv_lhs => rw [axis, hv, push_swap, Equiv.swap_apply_left]
  rfl


theorem axis_diag (t s : ℝ) (i : Fin 4) :
    axis K t s i i = t^2 * axis K 1 0 i i + s^2 * axis K 0 1 i i := by
  have hf : axis K t (-s) i i = axis K t s i i := by
    have he := axis_flip H 1 (by decide) t s i i
    by_cases hi : i = 1 <;> simpa [flip, hi] using he
  have hp (v : ℝ) : plane t v = t • plane 1 0 + v • plane 0 1 := by
    funext l
    fin_cases l <;> simp [plane, vec4_2, vec4_3]
  obtain ⟨B,hB⟩ := H.degree
  have e : axis K t s i i + axis K t (-s) i i =
      2 * (t^2 * axis K 1 0 i i + s^2 * axis K 0 1 i i) := by
    simp only [axis, hB, hp, map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  linarith

theorem axis_div (t s : ℝ) (j : Fin 4) :
    t * axis K t s 0 j = s * axis K t s 1 j := by
  have hw := H.ward (plane t s) _ (sym_dyad time) j
  change divergence (plane t s) (axis K t s) j = 0 at hw
  simp only [divergence, Fin.sum_univ_four, sgn_0, sgn_1] at hw
  change -1 * t * _ + 1 * s * _ + _ * 0 * _ + _ * 0 * _ = 0 at hw
  linarith

def longitudinal (K : Symbol) := axis K 1 0 1 1
def transverse (K : Symbol) := axis K 0 1 2 2

theorem axis_long (t s : ℝ) :
    axis K t s 0 0 = longitudinal K * s^2 ∧
    axis K t s 1 1 = longitudinal K * t^2 ∧
    axis K t s 0 1 = longitudinal K * t * s := by
  have h0 : axis K 1 0 0 0 = 0 := by simpa using axis_div H 1 0 0
  have h1 : axis K 0 1 1 1 = 0 := by simpa using (axis_div H 0 1 1).symm
  have hsym (u v : ℝ) : axis K u v 1 0 = axis K u v 0 1 :=
    H.symm _ _ (sym_dyad _) _ _
  have he : axis K 0 1 0 0 = axis K 1 0 1 1 := by
    linarith [axis_diag H 1 1 0, axis_diag H 1 1 1, axis_div H 1 1 0,
      axis_div H 1 1 1, hsym 1 1]
  have h11 : axis K t s 1 1 = longitudinal K * t^2 := by
    rw [axis_diag H, h1, longitudinal]
    ring
  refine ⟨?_,h11,?_⟩
  · rw [axis_diag H, h0, he, longitudinal]
    ring
  · by_cases ht : t = 0
    · subst t
      have hf := axis_flip H 1 (by decide) 0 s 0 1
      have hz : axis K 0 (-s) = axis K 0 s := by
        obtain ⟨B,hB⟩ := H.degree
        have hn : plane 0 (-s) = -plane 0 s := by
          funext i
          fin_cases i <;> simp [plane, vec4_2, vec4_3]
        simp [axis, hn, hB]
      simp [flip, hz] at hf
      simp only [mul_zero, zero_mul]
      linarith
    · apply mul_left_cancel₀ ht
      rw [axis_div H, h11]
      ring


theorem axis_perp (t s : ℝ) :
    axis K t s 2 2 = longitudinal K * t^2 + transverse K * s^2 ∧
    axis K t s 3 3 = longitudinal K * t^2 + transverse K * s^2 := by
  have he : axis K 1 0 1 1 = axis K 1 0 2 2 :=
    axis_swap H 1 2 rfl (by funext i; fin_cases i <;> rfl) 1 0
      (by funext i; fin_cases i <;> rfl)
  have hf : axis K t s 2 2 = axis K t s 3 3 :=
    axis_swap H 2 3 rfl (by funext i; fin_cases i <;> rfl) t s
      (by funext i; fin_cases i <;> rfl)
  rw [← hf, and_self, axis_diag H, ← he, longitudinal, transverse]
  ring

theorem axis_zero (t s : ℝ) (i r : Fin 4) (hir : i ≠ r) (h0 : r ≠ 0) (h1 : r ≠ 1) :
    axis K t s i r = 0 := by
  have he := axis_flip H r h0 t s i r
  simp [flip, hir, Ne.symm h1] at he
  linarith

/-- Evaluate the conserved family on a rest input to identify the two
measured coefficients, with no relation imposed between them. -/
theorem axis_eq (t s : ℝ) :
    let a := longitudinal K + transverse K
    let c := transverse K
    axis K t s = candidate a (-a) c (-c) a (plane t s) (dyad time) := by
  obtain ⟨h00,h11,h01⟩ := axis_long H t s
  obtain ⟨h22,h33⟩ := axis_perp H t s
  have f : Sym (axis K t s) := H.symm _ _ (sym_dyad _)
  have h02 := axis_zero H t s 0 2 (by decide) (by decide) (by decide)
  have h03 := axis_zero H t s 0 3 (by decide) (by decide) (by decide)
  have h12 := axis_zero H t s 1 2 (by decide) (by decide) (by decide)
  have h13 := axis_zero H t s 1 3 (by decide) (by decide) (by decide)
  have h23 := axis_zero H t s 2 3 (by decide) (by decide) (by decide)
  dsimp only
  rw [form_dyad]
  apply funext
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply funext <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [f 1 0, f 2 0, f 2 1, f 3 0, f 3 1, f 3 2, h00, h11, h01, h22, h33,
      h02, h03, h12, h13, h23, dyad, outer, time, plane, kdot, Fin.sum_univ_four,
      sgn, eta, vec4_2, vec4_3] <;> ring

end
end FromAxioms.WeakField
