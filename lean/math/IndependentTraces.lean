import math.CenteredGenerators
import Mathlib.RingTheory.Polynomial.Basic

/-!
# No polynomial relations among the independent centered traces

The symmetric algebra is polynomial on n variables. A surjective
change of its generators to the first trace and n-1 centered traces
is invertible by stabilization of kernels. Omitting the first
generator preserves independence.
-/
namespace Theory.MatrixOscillator.TraceBasis
noncomputable section
set_option autoImplicit false
open MvPolynomial

private theorem hopfian {R : Type*} [CommRing R] [IsNoetherianRing R] (f : R →+* R)
    (hf : Function.Surjective f) : Function.Injective f := by
  let K (i : ℕ) := RingHom.ker (f ^ i)
  obtain ⟨_,⟨i,rfl⟩,max⟩ := wellFounded_gt.has_min (Set.range K) ⟨_,0,rfl⟩
  have h (j : ℕ) (x : R) : x ∈ K j ↔ (f : R → R)^[j] x = 0 := by
    rw [← RingHom.coe_pow]
    exact RingHom.mem_ker
  have le : K i ≤ K (i+1) := by
    intro x hx
    rw [h,Function.iterate_succ_apply',(h i x).mp hx,map_zero]
  have eq : K i = K (i+1) := le.eq_or_lt.resolve_right (max _ ⟨i+1,rfl⟩)
  rw [RingHom.injective_iff_ker_eq_bot]
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := hf.iterate i x
  have hy : y ∈ K (i+1) := by
    rw [h,Function.iterate_succ_apply']
    exact hx
  exact (h i _).mp (eq.symm ▸ hy)

variable {n : ℕ} [NeZero n]

theorem independent : Function.Injective (expand n) := by
  let B := symmetricSubalgebra (Fin n) ℂ
  let F : Poly (Fin n) →ₐ[ℂ] B := (expand n).codRestrict B fun q =>
    symmetric n (show expand n q ∈ (expand n).range from ⟨_,rfl⟩)
  let E := (esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin _)).symm
  have onto : Function.Surjective F := by
    intro q
    have h : q.val ∈ (expand n).range := by rw [whole_range]; exact q.property
    obtain ⟨p,e⟩ := h
    exact ⟨p,Subtype.ext e⟩
  have inj := hopfian (E.toAlgHom.comp F).toRingHom (E.surjective.comp onto)
  exact fun _ _ e => inj (congrArg E (Subtype.ext e))

def raise (i : Fin (n-1)) : Fin n := ⟨i.val+1,by omega⟩

theorem raise_injective (n : ℕ) : Function.Injective (raise (n := n)) := by
  intro i j h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

def generators (n : ℕ) (i : Fin (n-1)) := matrixPower n (i.val+2)
def realize (n : ℕ) : Poly (Fin (n-1)) →ₐ[ℂ] Poly (Entry n) := aeval (generators n)

omit [NeZero n] in
theorem triangular (n : ℕ) :
    restrict.comp (realize n) = (expand n).comp (rename raise) := by
  ext i
  simp [expand,listOfPowers,realize,generators,raise,restrict_power]

theorem realize_injective : Function.Injective (realize n) := by
  intro f g e
  apply rename_injective raise (raise_injective n)
  apply independent
  change ((expand n).comp (rename raise)) f = ((expand n).comp (rename raise)) g
  rw [← triangular,AlgHom.comp_apply,AlgHom.comp_apply,e]

theorem realize_range : (realize n).range = singlets n := by
  rw [generators_finite,realize,aeval_range]
  rfl

end
end Theory.MatrixOscillator.TraceBasis
