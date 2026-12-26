import math.RuelleDiagonal
import math.BosePairings
import math.ExchangeMotion

/-!
# Totality of scattering packets on symmetric Fock space

Count overlapping pairs of slots. Exchange moves any offending pair to
the front. Refining its packets into subpackets does not introduce a new
overlap with an old slot, and the coincident-cell contribution vanishes.
-/
namespace Theory.Ruelle
open DiagonalEnergy ExchangeSpace WordTensor FockSlices
open scoped InnerProductSpace Classical
noncomputable section

variable {I M : Type*} (vel : I → Set Velocity)

def clash (a b : I) : ℕ := if Apart (vel a) (vel b) then 0 else 1

def cost (a : I) (l : List I) : ℕ := (l.map (clash vel a)).sum

def overlaps : List I → ℕ
  | [] => 0
  | a :: l => cost vel a l + overlaps l

theorem cost_cons (a b : I) (l : List I) :
    cost vel a (b::l) = clash vel a b + cost vel a l := by simp [cost]

theorem cost_mono {i a : I} (h : vel i ⊆ vel a) (l : List I) : cost vel i l ≤ cost vel a l := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih =>
    rw [cost_cons, cost_cons]
    apply Nat.add_le_add _ ih
    unfold clash
    by_cases ha : Apart (vel a) (vel j)
    · simp [ha, ha.mono h (Set.Subset.refl _)]
    · simp [ha]; split <;> decide

theorem overlaps_perm {l r : List I} (h : l.Perm r) : overlaps vel l = overlaps vel r := by
  induction h with
  | nil => rfl
  | cons i h ih =>
    rw [overlaps, overlaps, ih, cost, cost, (h.map _).sum_eq]
  | swap i j l =>
    have he : clash vel i j = clash vel j i := by
      unfold clash
      rw [show Apart (vel i) (vel j) ↔ Apart (vel j) (vel i) from ⟨Apart.symm,Apart.symm⟩]
    simp only [overlaps, cost_cons, he]
    omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem front {l : List I} (h : ¬l.Pairwise (fun i j => Apart (vel i) (vel j))) :
    ∃ a b r, l.Perm (a::b::r) ∧ ¬Apart (vel a) (vel b) := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases hl : l.Pairwise (fun i j => Apart (vel i) (vel j))
    · rw [List.pairwise_cons, and_iff_left hl] at h
      push Not at h
      obtain ⟨b,hb,hb'⟩ := h
      exact ⟨i,b,_,(List.perm_cons_erase hb).cons i,hb'⟩
    · obtain ⟨a,b,r,hp,ha⟩ := ih hl
      exact ⟨a,b,i::r,(hp.cons i).trans ((List.Perm.swap a i _).trans
        ((List.Perm.swap b i _).cons a)),ha⟩

theorem tensor_perm {x : Full M} (hx : Exchange 1 x) {l r : List (Space M)} (h : l.Perm r) :
    ⟪tensor l, x⟫_ℂ = ⟪tensor r, x⟫_ℂ := by
  induction h generalizing x with
  | nil => rfl
  | cons i _ ih =>
    change ⟪extend i _, x⟫_ℂ = ⟪extend i _, x⟫_ℂ
    rw [← reduce_right, ← reduce_right, ih (reduce_exchange _ _ hx)]
  | swap i j l => simpa only [List.nil_append, one_mul] using ExchangeMotion.swap_tensor hx [] j i l
  | trans _ _ h₁ h₂ => exact (h₁ hx).trans (h₂ hx)

def Families := {l : List I // l.Pairwise (fun i j => Apart (vel i) (vel j))}

namespace Bands
variable {vel} {v : I → Space M} (B : Bands vel v)
include B

theorem erase_all {x : Full M} (hx : Exchange 1 x)
    (hz : ∀ l : Families vel, ⟪tensor (l.val.map v), x⟫_ℂ = 0) (l : List I) :
    ⟪tensor (l.map v), x⟫_ℂ = 0 := by
  by_cases h : l.Pairwise (fun i j => Apart (vel i) (vel j))
  · exact hz ⟨l,h⟩
  obtain ⟨a,b,r,hp,ha⟩ := front vel h
  rw [tensor_perm hx (hp.map v)]
  apply B.erase_pair a b (tensor (r.map v))
  intro i j hi hj hij
  exact erase_all hx hz (i::j::r)
termination_by overlaps vel l
decreasing_by
  rw [overlaps_perm vel hp]
  have hi' := cost_mono vel hi r
  have hj' := cost_mono vel hj r
  simp only [overlaps, cost_cons, clash, ite_eq_left hij, ite_eq_right ha]
  omega

theorem elementary {x : Full M} (hz : ∀ l : List I, ⟪tensor (l.map v), x⟫_ℂ = 0)
    (l : List (Space M)) : ⟪tensor l, x⟫_ℂ = 0 := by
  induction l generalizing x with
  | nil => exact hz []
  | cons u l ih =>
    let T := bilinear.flip (tensor l)
    have ht : T.adjoint x = 0 := by
      apply B.total
      intro i
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪extend (v i) (tensor l), x⟫_ℂ = 0
      rw [← reduce_right]
      apply ih
      intro s
      rw [reduce_right]
      exact hz (i::s)
    change ⟪T u, x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, ht, inner_zero_right]

theorem bose_total : CyclicIsometry.Total (fun l : Families vel => bose v l.val) := by
  intro x hx
  apply Subtype.ext
  apply WordTensor.total
  apply B.elementary
  apply B.erase_all x.property
  intro l
  have he := hx l
  rw [bose_pair] at he
  exact (mul_eq_zero.mp he).resolve_left (weight_ne _)

end Bands
end
end Theory.Ruelle
