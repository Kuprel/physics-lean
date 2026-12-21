import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.DeriveCountable

/-!
# A countable set of polynomial tests

Only pairings with a rational complex polynomial in the given coordinates
and their conjugates need be studied. The coordinates may be dependent.
We keep the syntax of the polynomials so that a test has a finite description.
-/
namespace Theory.MatrixTests
noncomputable section
set_option autoImplicit false
open Set

inductive Test (ι : Type)
  | scalar (a b : ℚ)
  | entry (i : ι)
  | conj (p : Test ι)
  | add (p q : Test ι)
  | mul (p q : Test ι)
  deriving Countable

variable {X ι : Type} [TopologicalSpace X] (v : ι → C(X,ℂ))

def eval : Test ι → C(X,ℂ)
  | .scalar a b => algebraMap ℂ C(X,ℂ) ((a:ℂ) + (b:ℂ)*Complex.I)
  | .entry i => v i
  | .conj p => star (eval p)
  | .add p q => eval p + eval q
  | .mul p q => eval p * eval q

theorem constants (z : ℂ) :
    algebraMap ℂ C(X,ℂ) z ∈ closure (range (eval v)) := by
  let f := fun a b : ℝ => algebraMap ℂ C(X,ℂ) ((a:ℂ) + (b:ℂ)*Complex.I)
  have cf : Continuous (Function.uncurry f) :=
    (continuous_algebraMap _ _).comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have h : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have e : f z.re z.im = algebraMap ℂ C(X,ℂ) z := by unfold f; rw [Complex.re_add_im]
  rw [← e]
  refine map_mem_closure₂ cf (h z.re) (h z.im) ?_
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact ⟨.scalar a b,by simp [eval,f]⟩

variable [CompactSpace X]

def tests : StarSubalgebra ℂ C(X,ℂ) where
  carrier := closure (range (eval v))
  algebraMap_mem' := constants v
  add_mem' := by
    intro x y hx hy
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact ⟨.add p q,rfl⟩
  mul_mem' := by
    intro x y hx hy
    refine map_mem_closure₂ continuous_mul hx hy ?_
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact ⟨.mul p q,rfl⟩
  star_mem' := by
    intro x hx
    refine map_mem_closure continuous_star hx ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨.conj p,rfl⟩

theorem dense (sep : ∀ x y, (∀ i, v i x = v i y) → x = y) : DenseRange (eval v) := by
  have a : (tests v).SeparatesPoints := by
    intro x y h
    obtain ⟨i,u⟩ := not_forall.mp (mt (sep x y) h)
    exact ⟨_,⟨v i,show v i ∈ closure (range (eval v)) from
      subset_closure ⟨.entry i,rfl⟩,rfl⟩,u⟩
  have e := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ a
  intro f
  have h : f ∈ (tests v).topologicalClosure := by rw [e]; exact trivial
  change f ∈ closure (closure (range (eval v))) at h
  rwa [closure_closure] at h

theorem witness (sep : ∀ x y, (∀ i, v i x = v i y) → x = y)
    {F : C(X,ℂ) → ℝ} (c : Continuous F) {a : C(X,ℂ)} {r : ℝ} (b : r < F a) :
    ∃ p, r < F (eval v p) := by
  obtain ⟨_,h,⟨p,rfl⟩⟩ := mem_closure_iff.mp (dense v sep a)
    (F ⁻¹' Ioi r) (isOpen_Ioi.preimage c) b
  exact ⟨p,h⟩

end
end Theory.MatrixTests
