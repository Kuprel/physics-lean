import math.OpticalComparison

/-!
# The first omitted power of the wavelength bounds the field error
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

namespace Chart
variable {D : Set Event} {S : Fn} {A : ℕ → Two} {N : ℕ}

/-- Uniform over the whole compact set, including points away from
the central ray. The coefficients carry no wavelength dependence. -/
theorem packet_tail (hk : IsCompact D) (S : Fn) (A : ℕ → Two) (N k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ b, b ∈ D → ∀ i j,
      |tensor (packet S A N ε θ) b i j - tensor (packet S A (N+k) ε θ) b i j| ≤ M*ε^(N+1) := by
  induction k with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨M,hM,h⟩ := ih
    obtain ⟨B,hB,u⟩ := entries (A:=tensor (A (N+k+1)))
      (fun i j => (tensor_smooth _ i j).continuous) hk
    refine ⟨M+B,add_nonneg hM hB,fun ε he hu θ b hb i j => ?_⟩
    have e : tensor (packet S A (N+k.succ) ε θ) b i j =
        tensor (packet S A (N+k) ε θ) b i j +
        realize (oscillation S ε θ (N+k+1)) b * tensor (A (N+k+1)) b i j := by
      rw [Nat.add_succ,packet,packet,series]
      rfl
    rw [e,← sub_sub,add_mul]
    refine (abs_sub _ _).trans (add_le_add (h ε he hu θ b hb i j) ?_)
    rw [abs_mul,mul_comm B]
    exact mul_le_mul ((factor_bound S he.le θ (N+k+1) (point b)).trans
      (pow_le_pow_of_le_one he.le hu (by omega : N+1 ≤ N+k+1))) (u b hb i j)
      (abs_nonneg _) (pow_nonneg he.le _)

variable (C : Chart)

/-- N is the last order retained in the approximation. Matching through N+4 suffices for a pointwise bound of order N+1
against vacuum fields that start from the packet of order N+4. Its last coefficient must obey the slice constraints. -/
def Remainder (D : Set Event) (a : ℝ) (S : Fn) (A : ℕ → Two) (N : ℕ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ V, C.VacuumOn D V →
    Trace D a (tensor (packet S A (N+4) ε θ)) V →
    ∀ b, C.Reached D a b → ∀ i j,
      |tensor (packet S A N ε θ) b i j - V b i j| ≤ M*ε^(N+1)

theorem first_omitted (hk : IsCompact D) (a : ℝ) (h : C.Hierarchy D S A (N+4)) :
    C.Remainder D a S A N := by
  obtain ⟨L,l,long⟩ := C.comparison (m:=N+1) hk a h
  obtain ⟨T,t,tail⟩ := packet_tail hk S A N 4
  refine ⟨T+L,add_nonneg t l,fun ε he hu θ V hv h0 b hb i j => ?_⟩
  rw [add_mul]
  exact (abs_sub_le _ (tensor (packet S A (N+4) ε θ) b i j) _).trans
    (add_le_add (tail ε he hu θ b hb.1 i j) (long ε he hu θ V hv h0 b hb i j))

end Chart

end
end Theory.WKB
