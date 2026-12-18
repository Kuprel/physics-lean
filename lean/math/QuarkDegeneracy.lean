import math.QuarkChart
import math.MassPlane

/-!
# Observable parameters in the three-family charged current

With mass labels fixed, compare the exact basis equivalence on
the same open chart. Degeneracy of the last two rows leaves just
the two coordinates of the first probability row. Degeneracy
of the last two columns as well leaves only the corner.
-/
namespace Theory.QuarkChart
noncomputable section
open Matrix YukawaSpectrum QuarkConvention MassRephasing MassBlocks
variable {m d : Index → ℝ} {V W : CKM}

theorem unique (hm : Function.Injective m) (hd : Function.Injective d)
    (hf : Front V) (hg : Front W) (hn : ∀ i, V 0 i ≠ 0 ∧ V i 0 ≠ 0)
    (e : Equivalent m d V W) : V = W := by
  have ht (j : Index) : W 0 j = V 0 j := by
    rw [hg.top,← simple_moduli hm hd e]
    exact (hf.top j).symm
  have hs (i : Index) : W i 0 = V i 0 := by
    rw [hg.side,← simple_moduli hm hd e]
    exact (hf.side i).symm
  obtain ⟨U,B,hu,hb,rfl⟩ := e
  obtain ⟨p,_,rfl⟩ := (simple hm).mp hu
  obtain ⟨q,hq,rfl⟩ := (simple hd).mp hb
  have r (i : Index) : p i * q 0 = 1 := by
    apply (mul_eq_right₀ (hn i).2).mp
    calc
      _ = (diagonal p * V * diagonal q) i 0 := by rw [mul_diagonal,diagonal_mul]; ring
      _ = _ := hs i
  have s (j : Index) : p 0 * q j = 1 := by
    apply (mul_eq_right₀ (hn j).1).mp
    calc
      _ = (diagonal p * V * diagonal q) 0 j := by rw [mul_diagonal,diagonal_mul]; ring
      _ = _ := ht j
  ext i j
  have hi : p i = p 0 := mul_right_cancel₀ (by
    rw [← norm_ne_zero_iff,hq]; norm_num : q 0 ≠ 0) ((r i).trans (r 0).symm)
  rw [mul_diagonal,diagonal_mul,hi]
  linear_combination -(V i j) * s j

variable {a b c a' b' c' : ℝ} {z z' : ℂ}
  (h : Valid a b c z) (h' : Valid a' b' c' z')

include h h'

theorem four_parameters (hm : Function.Injective m) (hd : Function.Injective d) :
    Equivalent m d (matrix a b c z) (matrix a' b' c' z') ↔
      a = a' ∧ b = b' ∧ c = c' ∧ z = z' := by
  constructor
  · intro e
    have f := unique hm hd (front h) (front h') (no_zeros h) e
    have u := edge h
    have w := det h
    rw [f] at u w
    exact ⟨u.1.symm.trans (edge h').1,u.2.1.symm.trans (edge h').2.1,
      u.2.2.symm.trans (edge h').2.2,w.symm.trans (det h')⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨1,1,Rotation.identity,Rotation.identity,by simp⟩

theorem two_parameters (hm : Isolated m 0) (hr : Rest m 0) (hd : Function.Injective d) :
    Equivalent m d (matrix a b c z) (matrix a' b' c' z') ↔ a = a' ∧ b = b' := by
  rw [one_block hm hr hd (unitary h) (unitary h')]
  constructor
  · intro he
    exact ⟨(edge h).1.symm.trans ((he 0).trans (edge h').1),
      (edge h).2.1.symm.trans ((he 1).trans (edge h').2.1)⟩
  · rintro ⟨rfl,rfl⟩ j
    rw [top h,top h']

theorem one_parameter (hm : Isolated m 0) (hd : Isolated d 0) (hr : Rest m 0) (hs : Rest d 0) :
    Equivalent m d (matrix a b c z) (matrix a' b' c' z') ↔ a = a' := by
  rw [two_blocks hm hd hr hs (unitary h) (unitary h'),(edge h).1,(edge h').1]

end
end Theory.QuarkChart
