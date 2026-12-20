import math.BMNSphereOperator
import math.BMNSphereActions

/-!
# Reading the normal ordered pair shift from the curvature derivative
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Filter Topology

/-- The coefficients have to work for every amplitude and phase. -/
def Represents (g : ℝ) (n : ℕ) (K : Symbol) :=
  ∀ p t, HasDerivAt (totalEnergy p g n t) (K.value (p.a^2) (p.b^2)) 0

theorem symbol_unique {K L : Symbol}
    (h : ∀ p : Pair, K.value (p.a^2) (p.b^2) = L.value (p.a^2) (p.b^2)) :
    K = L := by
  have a := h ⟨1,0,0,0⟩
  have b := h ⟨0,1,0,0⟩
  have c := h ⟨1,1,0,0⟩
  simp [Symbol.value] at a b c
  rw [a,b] at c
  have m : K.mixed = L.mixed := by linarith
  cases K
  cases L
  congr

theorem Represents.unique {g : ℝ} {n : ℕ} {K L : Symbol}
    (h : Represents g n K) (k : Represents g n L) : K = L :=
  symbol_unique fun p => (h p 0).unique (k p 0)

theorem represents {g : ℝ} (hg : 0 ≤ g) {n : ℕ} (hn : 0 < n) :
    Represents g n (interaction (g*(n:ℝ)^2)) := total_deriv hg hn

/-- Interaction in the projected two-mode model. Neither the operator
coefficients nor its eigenvalue are specified here. -/
def Response (g : ℝ) (n : ℕ) (a : ℝ) :=
  ∃ K, Represents g n K ∧ Acts K (state (balanced 1)) ((a:ℂ) • state (balanced 1))

theorem response_iff {g : ℝ} (hg : 0 ≤ g) {n : ℕ} (hn : 0 < n) (a : ℝ) :
    Response g n a ↔ a = -2*(g*(n:ℝ)^2) := by
  constructor
  · rintro ⟨K,h,r⟩
    rw [h.unique (represents hg hn)] at r
    exact (pair_shift _ _).mp r
  · intro e
    exact ⟨_,represents hg hn,(pair_shift _ _).mpr e⟩

end
end Theory.PlaneWave.Sphere
