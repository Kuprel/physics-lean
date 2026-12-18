import math.WeylEquivalence

/-!
# Transport of quantum observables by a symplectic map

Relabeling the phase points preserves the Weyl relations. In a regular
irreducible system with finite-dimensional phase space, the relabeled
system is unitarily equivalent to the original one. The Hilbert space
itself need not be finite dimensional.
-/

namespace Theory.Weyl
open scoped InnerProductSpace
noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : Frame V}

/-- Symplecticity stated in terms of the alternating form in the Weyl phase. -/
def Symplectic (F : Frame V) (M : V ≃ₗ[ℝ] V) :=
  ∀ a b, ⟪F.J (M a),M b⟫_ℝ = ⟪F.J a,b⟫_ℝ

namespace System

variable (S : System F H) {M N : V ≃ₗ[ℝ] V}

def relabel (h : Symplectic F M) : System F H where
  W a := S.W (M a)
  zero v := by rw [map_zero,S.zero]
  mul a b v := by rw [S.mul,map_add]; simp only [phase,h a b]

def Implements (M : V ≃ₗ[ℝ] V) (U : H ≃ₗᵢ[ℂ] H) :=
  ∀ a v, U (S.W a v) = S.W (M a) (U v)

theorem relabel_irreducible (hi : S.Irreducible) (h : Symplectic F M) :
    (S.relabel h).Irreducible := by
  intro L hc ht
  apply hi L hc
  intro a
  obtain ⟨b,rfl⟩ := M.surjective a
  exact ht b

variable {S} {U R : H ≃ₗᵢ[ℂ] H}

theorem Implements.trans (hu : S.Implements M U) (hr : S.Implements N R) :
    S.Implements (M.trans N) (U.trans R) := by
  intro a v
  exact (congrArg R (hu a v)).trans (hr (M a) (U v))

theorem Implements.symm (hu : S.Implements M U) : S.Implements M.symm U.symm := by
  intro a v
  apply U.injective
  rw [hu,M.apply_symm_apply,U.apply_symm_apply,U.apply_symm_apply]

theorem Implements.matrix_element (hu : S.Implements M U) (a : V) (u v : H) :
    ⟪U u,S.W (M a) (U v)⟫_ℂ = ⟪u,S.W a v⟫_ℂ := by
  rw [← hu,U.inner_map_map]

theorem Implements.expectation (hu : S.Implements M U) (a : V) (u : H) :
    ⟪U u,S.W a (U u)⟫_ℂ = ⟪u,S.W (M.symm a) u⟫_ℂ := by
  simpa using hu.matrix_element (M.symm a) u u

variable (S) [FiniteDimensional ℝ V]

theorem relabel_regular (hr : S.Regular) (h : Symplectic F M) :
    (S.relabel h).Regular :=
  fun v => (hr v).comp M.toLinearMap.continuous_of_finiteDimensional

variable [MeasurableSpace V] [BorelSpace V] [CompleteSpace H] [Nontrivial H]

theorem implement (hr : S.Regular) (hi : S.Irreducible) (h : Symplectic F M) :
    ∃ U : H ≃ₗᵢ[ℂ] H, S.Implements M U :=
  S.unique (S.relabel h) hr hi (S.relabel_regular hr h) (S.relabel_irreducible hi h)

end System
end
end Theory.Weyl
