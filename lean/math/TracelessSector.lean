import math.TraceLifting

/-!
# Removing the trace oscillator at finite n

On the matrix side we take class functions unchanged by adding a scalar
matrix. On the fermion side we take alternating polynomials unchanged
by translating all particles together. Both spaces are defined without
reference to the diagonal map. This removes the extra oscillator in the
passage from a full matrix to a traceless one.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Matrix

variable {n : ℕ}

def translate (c : ℂ) : Poly (Entry n) →ₐ[ℂ] Poly (Entry n) :=
  aeval (fun a => X a + if a.1 = a.2 then C c else 0)

def shift (c : ℂ) : Poly (Fin n) →ₐ[ℂ] Poly (Fin n) :=
  aeval (fun i => X i + C c)

theorem translate_X (c : ℂ) (i j : Fin n) :
    translate c (X (i,j)) = X (i,j) + if i = j then C c else 0 := by simp [translate]

theorem shift_X (c : ℂ) (i : Fin n) : shift c (X i) = X i + C c := by simp [shift]

theorem read_translate (c : ℂ) (A : Mat n) (f : Poly (Entry n)) :
    read A (translate c f) = read (A + c • 1) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [translate, read_C]
  | add f g h k => simp [h,k]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    simp only [map_mul, h, translate_X, map_add, read_X, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases e : i = j <;> simp [e, read_C]

theorem ClassFunction.translate_class {f : Poly (Entry n)} (h : ClassFunction f) (c : ℂ) :
    ClassFunction (translate c f) := by
  intro A B C l r
  rw [read_translate, read_translate, ← h (A + c • 1) B C l r, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, r]

theorem restrict_translate (c : ℂ) (f : Poly (Entry n)) :
    restrict (translate c f) = shift c (restrict f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [translate, restrict, shift]
  | add f g h k => simp [h,k]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    rw [map_mul, map_mul, map_mul, map_mul, h, translate_X, map_add, restrict_X]
    by_cases d : i = j <;> simp [d, shift_X, show ∀ r : ℂ, restrict (n := n) (C r) = C r by
      intro r; simp [restrict]]

theorem radial_translate (c : ℂ) (f : Poly (Entry n)) :
    radial (translate c f) = shift c (radial f) := by
  rw [radial, radial, map_mul, restrict_translate, show shift c (sea n) = sea n from sea_shift _]

/-- Conjugation invariance and no dependence on the trace coordinate. -/
def singlets (n : ℕ) : Subalgebra ℂ (Poly (Entry n)) where
  carrier := {f | ClassFunction f ∧ ∀ c, translate c f = f}
  algebraMap_mem' a := by
    change ClassFunction (C a : Poly (Entry n)) ∧ _
    exact ⟨fun _ _ _ _ _ => by rw [read_C, read_C], fun _ => by rw [AlgHom.commutes]⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨fun A B C l r => by rw [map_add, hf A B C l r, hg A B C l r, map_add],
      fun c => by rw [map_add, h c, k c]⟩
  mul_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨fun A B C l r => by rw [map_mul, hf A B C l r, hg A B C l r, map_mul],
      fun c => by rw [map_mul, h c, k c]⟩

/-- Fermionic exchange and no dependence on the center of mass. -/
def relative (n : ℕ) : Submodule ℂ (Poly (Fin n)) where
  carrier := {p | Alternating p ∧ ∀ c, shift c p = p}
  zero_mem' := ⟨fun _ => by rw [map_zero, mul_zero], fun _ => map_zero _⟩
  add_mem' := by
    rintro p q ⟨hp,h⟩ ⟨hq,k⟩
    exact ⟨fun σ => by rw [map_add, hp σ, hq σ, mul_add], fun c => by rw [map_add, h c, k c]⟩
  smul_mem' := by
    rintro a p ⟨hp,h⟩
    exact ⟨fun σ => by rw [map_smul, hp σ, mul_smul_comm], fun c => by rw [map_smul, h c]⟩

theorem sea_mem (n : ℕ) : sea n ∈ relative n := ⟨sea_alternating n, fun _ => sea_shift _⟩

theorem singlet_invariant {f : Poly (Entry n)} (hf : f ∈ singlets n) : Invariant f :=
  hf.1.invariant

theorem radial_mem {f : Poly (Entry n)} (hf : f ∈ singlets n) : radial f ∈ relative n := by
  refine ⟨factor_iff.mpr ⟨_,hf.1.symmetric,rfl⟩, fun c => ?_⟩
  rw [← radial_translate, hf.2]

theorem relative_iff {p : Poly (Fin n)} :
    p ∈ relative n ↔ ∃! f ∈ singlets n, radial f = p := by
  constructor
  · intro hp
    obtain ⟨f,⟨h,e⟩,unique⟩ := class_iff_alternating.mp hp.1
    refine ⟨f,⟨⟨h, fun c => ?_⟩,e⟩,fun g hg => unique g ⟨hg.1.1,hg.2⟩⟩
    apply restrict_injective (h.translate_class c).invariant h.invariant
    apply mul_right_cancel₀ (sea_ne n)
    change radial (translate c f) = radial f
    rw [radial_translate, e, hp.2]
  · rintro ⟨f,⟨h,rfl⟩,_⟩
    exact radial_mem h

def correspondence (n : ℕ) : singlets n ≃ₗ[ℂ] relative n :=
  LinearEquiv.ofBijective
    (show singlets n →ₗ[ℂ] relative n from
      { toFun := fun f => ⟨radial f, radial_mem f.property⟩
        map_add' := fun f g => Subtype.ext (by simp [radial, add_mul])
        map_smul' := fun c f => Subtype.ext (by simp [radial]) })
    ⟨fun f g e => Subtype.ext (restrict_injective (singlet_invariant f.property)
      (singlet_invariant g.property) (mul_right_cancel₀ (sea_ne n) (congrArg Subtype.val e))),
     fun p => by
       obtain ⟨f,⟨hf,e⟩,_⟩ := relative_iff.mp p.property
       exact ⟨⟨f,hf⟩,Subtype.ext e⟩⟩

theorem correspondence_apply (f : singlets n) : (correspondence n f).val = radial f.val := rfl

end
end Theory.MatrixOscillator
