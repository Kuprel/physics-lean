import math.TimeVectors
import math.TimeBlocks

/-!
# Positivity for all Schwartz words

The two half depths adjoining the reflection plane add to the same
depth used everywhere else. A common imaginary translation identifies
the reflected concatenation exactly. Fubini gives the Gram identity
before the limit, so no exchange of singular boundary limits is needed.
-/
namespace Theory.TimeGram
open TimeGaps TimeVectors TimeBlocks SectionDecay
open SlicePath (reflected move)

open Complex MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {m n k : ℕ} {t : ℝ}

def row (r : Times k) (y : ℝ) (F : Tests k) := sequence (positions r y) (q r F)

def pair {α : Type} (f : Fin m → α) (g : Fin n → α) := Fin.append (reverse f) g

def depth (m : ℕ) (y : ℝ) : ℂ := (m:ℂ) * (-(y:ℂ)*I)

theorem left (i : Fin m) (a : Times m) (b : Times n) (y : ℝ) :
    positions (pair a b) y (i.castAdd n) = conj (positions a y i.rev) + depth m y := by
  have h : i.val+1 ≤ m := i.isLt
  simp only [positions,line,speed,pair,Fin.append_left,reverse,Fin.val_castAdd,
    Fin.val_rev,Nat.cast_sub h,Nat.cast_add,Nat.cast_one,depth,map_add,map_mul,
    map_neg,map_sub,map_natCast,map_div₀,map_one,map_ofNat,conj_I,conj_ofReal,ofReal_add,ofReal_sub,ofReal_div,ofReal_one,
    ofReal_ofNat,ofReal_natCast]
  ring

theorem right (i : Fin n) (a : Times m) (b : Times n) (y : ℝ) :
    positions (pair a b) y (i.natAdd m) = positions b y i + depth m y := by
  simp [positions,line,speed,pair,depth]
  ring

theorem combine (a : Times m) (b : Times n) (y : ℝ) (F : Tests m) (G : Tests n) :
    row (pair a b) y (pair F G) =
      move (depth m y) (reflected (row a y F) ++ row b y G) := by
  unfold row TimeGaps.sequence move reflected
  rw [List.map_append,List.map_reverse,List.map_ofFn,List.map_ofFn,
    List.map_ofFn,← reverse_list,← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  cases i using Fin.addCases with
  | left j =>
    rw [Fin.append_left,left]
    simp only [Function.comp_apply,reverse,q,pair,Fin.append_left]
  | right j =>
    rw [Fin.append_right,right]
    simp only [Function.comp_apply,q,pair,Fin.append_right]

theorem ordered (r : Times k) {y : ℝ} (p : 0 < y) (F : Tests k) :
    SlicePath.Origin 0 (row r y F) :=
  TimeGaps.origin (below r p) _

end
end Theory.TimeGram
