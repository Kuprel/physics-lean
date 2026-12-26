import Mathlib
import math.Irreducible

/-!
# Ordered vacuum pairings

The first field is contracted once with each possible partner. Deleting
that pair keeps the relative order of the other fields, which matters
for a complex two-point function. The number n bounds the word length.
-/
namespace Theory.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology

variable {T : Type*}

def contract (B : T → T → ℂ) (f : T) (W : List T → ℂ) (p : List T) : List T → ℂ
  | [] => 0
  | g :: l => B f g * W (p ++ l) + contract B f W (p ++ [g]) l

def pair (B : T → T → ℂ) : ℕ → List T → ℂ
  | 0, _ => 1
  | _+1, [] => 1
  | n+1, f::l => contract B f (pair B n) [] l

def wick (B : T → T → ℂ) (x : List T) := pair B x.length x

theorem contract_congr {B : T → T → ℂ} {f : T} {W V : List T → ℂ}
    (p l : List T) (h : ∀ s : List T, s.length < p.length+l.length → W s = V s) :
    contract B f W p l = contract B f V p l := by
  induction l generalizing p with
  | nil => rfl
  | cons g l ih =>
    rw [contract,contract,h (p++l) (by simp),ih (p++[g])]
    simpa [add_assoc,add_comm,add_left_comm] using h

theorem pair_eq {B : T → T → ℂ} {W : List T → ℂ} (h0 : W [] = 1)
    (h : ∀ f l, W (f::l) = contract B f W [] l) (n : ℕ) (l : List T) (hl : l.length ≤ n) :
    pair B n l = W l := by
  induction n generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    rw [he,pair,h0]
  | succ n ih =>
    cases l with
    | nil => rw [pair,h0]
    | cons f l =>
      rw [pair,h]
      apply contract_congr
      intro s hs
      simp only [List.length_nil,zero_add,List.length_cons] at *
      exact ih s (by omega)

theorem wick_two (B : T → T → ℂ) (x y : T) : wick B [x,y] = B x y := by
  simp [wick,pair,contract]

variable {ι : Type*} {u : Filter ι} {B : T → T → ℂ} {A : ι → T → T → ℂ}

theorem contract_limit (h : ∀ f g, Tendsto (fun i => A i f g) u (𝓝 (B f g)))
    {V : ι → List T → ℂ} {W : List T → ℂ}
    (hw : ∀ l, Tendsto (fun i => V i l) u (𝓝 (W l))) (f : T) (p l : List T) :
    Tendsto (fun i => contract (A i) f (V i) p l) u (𝓝 (contract B f W p l)) := by
  induction l generalizing p with
  | nil => exact tendsto_const_nhds
  | cons g l ih => exact ((h f g).mul (hw (p++l))).add (ih (p++[g]))

theorem wick_limit (h : ∀ f g, Tendsto (fun i => A i f g) u (𝓝 (B f g))) (l : List T) :
    Tendsto (fun i => wick (A i) l) u (𝓝 (wick B l)) := by
  suffices ∀ n l, Tendsto (fun i => pair (A i) n l) u (𝓝 (pair B n l)) from this _ _
  intro n
  induction n with
  | zero => exact fun _ => tendsto_const_nhds
  | succ n ih =>
    intro l
    cases l with
    | nil => exact tendsto_const_nhds
    | cons f l => exact contract_limit h (V := fun i => pair (A i) n) ih f [] l


theorem wick_map {S : Type*} (g : T → S) (D : S → S → ℂ) (l : List T) :
    wick D (l.map g) = wick (fun x y => D (g x) (g y)) l := by
  unfold wick
  rw [List.length_map]
  generalize l.length = n
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons f l =>
      simp only [List.map_cons,pair]
      have H : ∀ (x y : List T),
          contract D (g f) (pair D n) (x.map g) (y.map g) =
            contract (fun a b => D (g a) (g b)) f (pair (fun a b => D (g a) (g b)) n) x y := by
        intro x y
        induction y generalizing x with
        | nil => rfl
        | cons a y hy =>
          simp only [List.map_cons,contract,← List.map_append,ih]
          rw [← hy]
          simp
      exact H [] l


end
end Theory.FreeField
