import math.TracelessSector

/-!
# Exchange, translation and the particle Laplacian

The free Laplacian commutes with relabeling the particles and with
translation of the center of mass. Consequently its commutators with
symmetric translation invariant multipliers preserve the relative
fermion sector.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Equiv

variable {n : ℕ}

theorem derivative_shift (c : ℂ) (i : Fin n) (p : Poly (Fin n)) :
    pderiv i (shift c p) = shift c (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, shift_X, hp, map_add,
      pderiv_C, add_zero]
    by_cases e : j = i <;> simp [e]

theorem lap_shift (c : ℂ) (p : Poly (Fin n)) :
    lap id (shift c p) = shift c (lap id p) := by
  simp only [lap_apply, derivative_shift, map_sum]

theorem lap_rename (σ : Perm (Fin n)) (p : Poly (Fin n)) :
    lap id (rename σ p) = rename σ (lap id p) := by
  rw [lap_apply, lap_apply, map_sum, ← Equiv.sum_comp σ]
  simp only [id_eq, pderiv_rename σ.injective]

theorem lap_relative {p : Poly (Fin n)} (hp : p ∈ relative n) : lap id p ∈ relative n := by
  constructor
  · intro σ
    rw [← lap_rename, hp.1, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  · intro c
    rw [← lap_shift, hp.2]

theorem relative_lift {f : Poly (Entry n)} (hf : Invariant f) (h : radial f ∈ relative n) :
    f ∈ singlets n := by
  obtain ⟨g,⟨hg,e⟩,_⟩ := relative_iff.mp h
  have eq := restrict_injective (singlet_invariant hg) hf (mul_right_cancel₀ (sea_ne n) e)
  exact eq ▸ hg

theorem relative_mul {f : Poly (Entry n)} (hf : f ∈ singlets n)
    {p : Poly (Fin n)} (hp : p ∈ relative n) : restrict f * p ∈ relative n := by
  obtain ⟨g,⟨hg,rfl⟩,_⟩ := relative_iff.mp hp
  rw [← radial_mul]
  exact radial_mem ((singlets n).mul_mem hf hg)

theorem relative_iter {f : Poly (Entry n)} (hf : f ∈ singlets n)
    {p : Poly (Fin n)} (hp : p ∈ relative n) (k : ℕ) :
    iter id k (restrict f) p ∈ relative n := by
  induction k generalizing p with
  | zero => exact relative_mul hf hp
  | succ k ih =>
    rw [iter_succ]
    exact (relative n).sub_mem (lap_relative (ih hp)) (ih (lap_relative hp))

/-- The same operator construction uses the index pairing of the given oscillator. -/
def lower {ι : Type} [Fintype ι] (e : ι → ι) (k : ℕ) (f : Poly ι) : Module.End ℂ (Poly ι) :=
  (scale k)⁻¹ • iter e k (dagger e f)

open CompletedFock
open scoped InnerProductSpace

theorem lower_adjoint {ι : Type} [Fintype ι] {e : ι → ι} (he : Function.Involutive e)
    {k : ℕ} {f : Poly ι} (h : f.IsHomogeneous k) (p q : Poly ι) :
    ⟪embed (f * p),embed q⟫_ℂ = ⟪embed p,embed (lower e k f q)⟫_ℂ := by
  rw [lower, LinearMap.smul_apply, map_smul, inner_smul_right, (leading he h).2,
    inv_mul_cancel_left₀ (scale_ne k)]

theorem radial_lower {f g : Poly (Entry n)} (hf : Invariant f) (hg : Invariant g) (k : ℕ) :
    radial (lower Prod.swap k f g) = lower id k (restrict f) (radial g) := by
  rw [lower, lower, LinearMap.smul_apply, LinearMap.smul_apply, ← restrict_dagger,
    ← (iter_radial hf.dagger_swap hg k).2]
  simp [radial]

end
end Theory.MatrixOscillator
