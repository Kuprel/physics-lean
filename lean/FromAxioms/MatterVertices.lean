import FromAxioms.ChargeTests
import FromAxioms.HiggsTerms

/-!
# Classifying nonderivative fermion bilinears

Use only left-handed Weyl fields, conjugating each right-handed field.
The search allows every ordered pair, including two singlets, two
doublets and identical fields. A scalar slot may be absent. At dimension
four there is at most one such slot. The only neutral possibilities are
the three Yukawa channels and their reversals. The two doublet indices
in each channel have just one invariant bilinear contraction up to scale.
-/
namespace FromAxioms.MatterVertices
open Charges HiggsTerms RegulatedWard ChiralRegulator UniversalWard
noncomputable section

inductive Weyl | Q | U | D | L | E deriving DecidableEq
open Weyl

def y (q e : ℝ) : Weyl → ℝ
  | Q => left q e .quark
  | U => -right q e .up
  | D => -right q e .down
  | L => left q e .lepton
  | E => -right q e .electron

def scalarY : Option Scalar → ℝ
  | none => 0
  | some a => charge a

def oriented (i j : Weyl) (s : Option Scalar) :=
  (i = Q ∧ j = U ∧ s = some .direct) ∨
  (i = Q ∧ j = D ∧ s = some .conjugate) ∨
  (i = L ∧ j = E ∧ s = some .conjugate)

private def unitY : Weyl → ℤ
  | Q => 1
  | U => -4
  | D => 2
  | L => -3
  | E => 6

private def slot : Option Scalar → ℤ
  | none => 0
  | some .direct => 3
  | some .conjugate => -3

private theorem catalogue (i j : Weyl) (s : Option Scalar) :
    unitY i + unitY j + slot s = 0 ↔ oriented i j s ∨ oriented j i s := by
  rcases s with _|⟨_|_⟩ <;> cases i <;> cases j <;>
    norm_num [slot,unitY,oriented] <;> decide

theorem pairs {q e : ℝ} (h : Consistent (family q e)) (i j : Weyl) (s : Option Scalar) :
    y q e i + y q e j + scalarY s = 0 ↔ oriented i j s ∨ oriented j i s := by
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp h
  have hy (a : Weyl) : 6 * y (2/3) (-1) a = unitY a := by
    cases a <;> norm_num [y,left,right,neutrino,down,unitY]
  have hs : 6 * scalarY s = slot s := by
    rcases s with _|⟨_|_⟩ <;> norm_num [slot,scalarY,charge]
  have he : 6 * (y (2/3) (-1) i + y (2/3) (-1) j + scalarY s) =
      ((unitY i + unitY j + slot s : ℤ):ℝ) := by
    push_cast
    rw [mul_add,mul_add,hy,hy,hs]
  rw [← catalogue,← Int.cast_eq_zero (α := ℝ),← he]
  simp

theorem from_tests {g : Kind → ℝ} {q e τ : ℝ} {B C : Background}
    (ht : 0 < τ) (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    (G : Gravity (family q e) g) (P : Geometry (Channels (family q e)))
    (h : four (family q e) g τ P B C) (i j : Weyl) (s : Option Scalar) :
    y q e i + y q e j + scalarY s = 0 ↔ oriented i j s ∨ oriented j i s :=
  pairs ((four_iff G P B C ht (ChargeTests.allowed q e) hi).mp h) i j s

def bilinear (a b c d x y u v : ℂ) := a*x*u + b*x*v + c*y*u + d*y*v

def singlet (a b c d : ℂ) :=
  ∀ r s t w : ℂ, r*w - s*t = 1 → ∀ x y u v : ℂ,
    bilinear a b c d (r*x+s*y) (t*x+w*y) (r*u+s*v) (t*u+w*v) = bilinear a b c d x y u v

/-- The invariant contraction is a multiple of xv − yu. -/
theorem unique (a b c d : ℂ) : singlet a b c d ↔
    ∀ x y u v, bilinear a b c d x y u v = b * (x*v-y*u) := by
  constructor
  · intro h
    have ha := h 1 1 0 1 (by norm_num) 1 0 0 1
    have hd := h 1 0 1 1 (by norm_num) 0 1 1 0
    have hb := h 0 (-1) 1 0 (by norm_num) 1 0 0 1
    simp [bilinear] at ha hd hb
    intro x y u v
    unfold bilinear
    rw [ha,hd,show c = -b by linear_combination -hb]
    ring
  · intro h r s t w he x y u v
    rw [h,h]
    linear_combination b * (x*v-y*u) * he

end
end FromAxioms.MatterVertices
