import math.DropletEquation
import math.TraceHusimi
import math.HusimiGray

/-!
# Trace readings from a half-space field

Solve the linear equation for every fermionic transition density.
Its boundary moments compute the independently defined matrix word
pairings. The complex fields include off-diagonal matrix elements.
-/
namespace Theory
noncomputable section
set_option autoImplicit false
open CompletedFock MeasureTheory Filter Topology
open Real (pi)
open scoped InnerProductSpace ComplexConjugate

namespace Husimi
open FockSlice QuantumField MatrixOscillator

theorem symbol_bound {n : ℕ} {p q : Fock (Fin n)} (h : Alternating p) (g : Alternating q)
    (z : ℂ) : ‖symbol p q z‖ ≤ (‖embed p‖^2 + ‖embed q‖^2)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (add_le_add (exclusion h z) (exclusion g z))
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2))
  simp only [density, evaluation, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h0 : 0 ≤ PlaneGaussian.gaussian z := (Real.exp_pos _).le
  rw [atPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
    mul_right_comm, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ h0
  apply (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  nlinarith [sq_nonneg (‖embed (slice i z p)‖ - ‖embed (slice i z q)‖)]

theorem reverse {n : ℕ} (p q : Fock (Fin n)) (z : ℂ) :
    conj (symbol p q z) = symbol q p z := by
  simp only [symbol, atPoint, map_sum, map_mul, inner_conj_symm, Complex.conj_ofReal]
end Husimi

namespace Droplet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def boundaryValue (u : Profile E) (z : ℂ) := limUnder (𝓝[>] (0:ℝ)) (u z.re z.im)

theorem recover {f : ℂ → E} (hc : Continuous f) {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) :
    boundaryValue (surface f) = f := by
  funext z
  exact (boundary hc hb z).limUnder_eq

end Droplet

namespace MatrixOscillator
open Droplet

variable {n : ℕ} [NeZero n]

def bulk (l r : List (Letter n)) : Profile ℂ := surface (transition l r)

theorem bulk_solves (l r : List (Letter n)) : Solves (bulk l r) :=
  solves (Husimi.symbol_integrable _ _)

theorem transition_bound (l r : List (Letter n)) (z : ℂ) :
    ‖transition l r z‖ ≤ (‖matrixState l‖^2 + ‖matrixState r‖^2)/2 := by
  rw [← (unitary n).norm_map, ← (unitary n).norm_map (matrixState r), match_word, match_word]
  have h := Husimi.symbol_bound (orbital_mem ⟨particleWord l,particleWord_mem l⟩).1
    (orbital_mem ⟨particleWord r,particleWord_mem r⟩).1 z
  rw [orbital_embed, orbital_embed] at h
  exact h

theorem bulk_boundary (l r : List (Letter n)) :
    boundaryValue (bulk l r) = transition l r :=
  recover (Husimi.symbol_continuous _ _) (transition_bound l r)

theorem bulk_mass (l r : List (Letter n)) :
    (∫ z, boundaryValue (bulk l r) z) = (pi:ℂ) * n * ⟪matrixState l, matrixState r⟫_ℂ := by
  rw [bulk_boundary, transition_mass]

theorem bulk_create (l r : List (Letter n)) (i : Fin (n-1)) :
    (∫ z : ℂ, z ^ (i.val+2) * boundaryValue (bulk l r) z) =
      (pi:ℂ) * ⟪matrixState l, matrixState ((i,true)::r)⟫_ℂ := by
  rw [bulk_boundary, transition_trace]

theorem bulk_lower (l r : List (Letter n)) (i : Fin (n-1)) :
    (∫ z : ℂ, conj z ^ (i.val+2) * boundaryValue (bulk l r) z) =
      (pi:ℂ) * ⟪matrixState l, matrixState ((i,false)::r)⟫_ℂ := by
  have h := congrArg (conj : ℂ → ℂ) (bulk_create r l i)
  rw [← integral_conj, map_mul, Complex.conj_ofReal, inner_conj_symm,
    (matrix_core n).adjoint, bulk_boundary] at h
  rw [bulk_boundary]
  simp only [map_mul, map_pow, transition, Husimi.reverse] at h
  exact h

end MatrixOscillator
end
end Theory
