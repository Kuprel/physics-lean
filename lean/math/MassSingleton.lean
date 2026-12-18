import math.MassBlocks
import math.QuarkConvention

/-!
# A single nondegenerate mass opposite a simple spectrum

With one isolated row and all other row masses equal, the moduli
in that row completely classify the charged current up to basis
changes. Arbitrary zero entries are allowed.
-/
namespace Theory.MassBlocks
noncomputable section
open Matrix YukawaSpectrum MassRephasing QuarkConvention
variable {n : ℕ} {m d : Fin n → ℝ} {i j : Fin n} {A V W : Mat n}

def Isolated (m : Fin n → ℝ) (i : Fin n) := ∀ k, m k = m i → k = i
def Rest (m : Fin n → ℝ) (i : Fin n) := ∀ k l, k ≠ i → l ≠ i → m k = m l

theorem Equivalent.adjoint (h : Equivalent m d V W) : Equivalent d m Vᴴ Wᴴ := by
  obtain ⟨U,B,hu,hb,rfl⟩ := h
  exact ⟨_,_,hb.adjoint,hu.adjoint,by rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc]⟩

theorem Equivalent.symm (h : Equivalent m d V W) : Equivalent m d W V := by
  obtain ⟨U,B,hu,hb,rfl⟩ := h
  exact ⟨_,_,hu.adjoint,hb.adjoint,by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu.unitary,Matrix.one_mul,
      Matrix.mul_assoc,mul_eq_one_comm.mp hb.unitary,Matrix.mul_one]⟩

theorem Equivalent.trans {T : Mat n} (h : Equivalent m d V W) (g : Equivalent m d W T) :
    Equivalent m d V T := by
  obtain ⟨U,B,hu,hb,rfl⟩ := h
  obtain ⟨X,Y,hx,hy,rfl⟩ := g
  exact ⟨_,_,hx.mul hu,hb.mul hy,by simp only [Matrix.mul_assoc]⟩

theorem Rotation.row (h : Rotation m A) (hi : Isolated m i) (V : Mat n) (j : Fin n) :
    (A * V) i j = A i i * V i j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun k _ hk => by rw [h.block i k (fun e => hk (hi k e.symm)),zero_mul]

theorem Rotation.diagonal_norm (h : Rotation m A) (hi : Isolated m i) :
    ‖A i i‖ = 1 := by
  have e := h.row hi Aᴴ i
  rw [mul_eq_one_comm.mp h.unitary,one_apply_eq,conjTranspose_apply] at e
  have hn := congrArg norm e
  simp only [norm_one,norm_mul,norm_star] at hn
  nlinarith [norm_nonneg (A i i)]

theorem Rotation.col (h : Rotation m A) (hi : Isolated m i) (V : Mat n) (j : Fin n) :
    (V * A) j i = V j i * A i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun k _ hk => by rw [h.block k i (fun e => hk (hi k e)),mul_zero]

theorem modulus (hi : Isolated m i) (hj : Isolated d j) (h : Equivalent m d V W) :
    ‖V i j‖ = ‖W i j‖ := by
  obtain ⟨U,B,hu,hb,rfl⟩ := h
  rw [hb.col hj,hu.row hi,norm_mul,norm_mul,hu.diagonal_norm hi,hb.diagonal_norm hj,
    one_mul,mul_one]

theorem same_row (hr : Rest m i) (hv : Vᴴ*V = 1) (hw : Wᴴ*W = 1)
    (e : ∀ j, V i j = W i j) : Rotation m (W * Vᴴ) := by
  refine ⟨product hw (by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hv]),?_⟩
  intro k l hkl
  have hn := ne_of_apply_ne m hkl
  by_cases hk : k = i
  · subst k
    have he : (W * Vᴴ) i l = (V * Vᴴ) i l := by simp only [Matrix.mul_apply,e]
    rw [he,mul_eq_one_comm.mp hv,one_apply_ne hn]
  have hl : l = i := Classical.byContradiction fun h => hkl (hr k l hk h)
  subst l
  have he : (W * Vᴴ) k i = (W * Wᴴ) k i := by
    simp only [Matrix.mul_apply,conjTranspose_apply,e]
  rw [he,mul_eq_one_comm.mp hw,one_apply_ne hn]

theorem row_criterion (hr : Rest m i) (hv : Vᴴ*V = 1) (hw : Wᴴ*W = 1)
    (h : ∀ j, ‖V i j‖ = ‖W i j‖) : Equivalent m d V W := by
  let p (j : Fin n) := adjust (V i j)
  let q (j : Fin n) := adjust (W i j)
  have hp : Rotation d (diagonal p) := Rotation.phase fun _ => unit _
  have hq : Rotation d (diagonal q) := Rotation.phase fun _ => unit _
  have e (j : Fin n) : (V * diagonal p) i j = (W * diagonal q) i j := by
    rw [mul_diagonal,mul_diagonal]
    exact (align _).trans ((congrArg Complex.ofReal (h j)).trans (align _).symm)
  have r := same_row hr (product hv hp.unitary) (product hw hq.unitary) e
  refine ⟨_,_,r,hp.mul hq.adjoint,?_⟩
  rw [← Matrix.mul_assoc _ (diagonal p),Matrix.mul_assoc _ V,
    Matrix.mul_assoc (W * diagonal q),product hv hp.unitary,Matrix.mul_one,Matrix.mul_assoc,
    mul_eq_one_comm.mp hq.unitary,Matrix.mul_one]

theorem one_block (hi : Isolated m i) (hr : Rest m i) (hd : Function.Injective d)
    (hv : Vᴴ*V = 1) (hw : Wᴴ*W = 1) :
    Equivalent m d V W ↔ ∀ j, ‖V i j‖ = ‖W i j‖ :=
  ⟨fun h _ => modulus hi (fun _ e => hd e) h,row_criterion hr hv hw⟩

theorem row_sum (hv : Vᴴ*V = 1) (i : Fin n) : ∑ j, ‖V i j‖^2 = 1 := by
  have h := congrArg (fun A : Mat n => A i i) (mul_eq_one_comm.mp hv)
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,one_apply_eq] at h
  exact_mod_cast h

theorem column_sum (hv : Vᴴ*V = 1) (i : Fin n) : ∑ j, ‖V j i‖^2 = 1 := by
  simpa only [conjTranspose_apply,norm_star] using row_sum
    (V := Vᴴ) (by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hv]) i

end
end Theory.MassBlocks
