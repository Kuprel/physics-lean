import math.LaboratorySpectra
import math.InclusiveDecay

/-!
# Resolved weak vertices and neutral decay counts

The incoming and outgoing family amplitudes are independent complex
coordinates. The outgoing coordinate already belongs to the dual
space. Three choices of vertex select up, down and charged lepton.
The detector sums all ordered channels at a common resolution.
-/
namespace Theory
noncomputable section
open Matrix YukawaSpectrum GaugeMasses Filter Topology
open scoped ComplexOrder

namespace WeakReadings

abbrev Family := Fin 3 → ℂ
abbrev Vertex := Family →ₗ[ℂ] Family →ₗ[ℂ] ℂ
def basis (i : Fin 3) : Family := Pi.single i 1
def table (F : Vertex) : Mat 3 := Matrix.of (fun i j => F (basis i) (basis j))

theorem expansion (x : Family) : ∑ i, x i • basis i = x := by
  funext i
  simp [basis,Finset.sum_apply,Pi.single_apply]

theorem matrix (F : Vertex) (x y : Family) : F x y = x ⬝ᵥ (table F *ᵥ y) := by
  conv_lhs => rw [← expansion x,← expansion y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    dotProduct,mulVec,table,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def strength (Y : Mat 3) (i : Fin 3) :=
  (posSemidef_conjTranspose_mul_self Y).isHermitian.eigenvalues i

/-- Each pair of squared gains is separated by some threshold. -/
def resolved (Y : Mat 3) : Prop :=
  ∀ i j, i ≠ j → ∃ t : ℝ, (strength Y i < t ∧ t < strength Y j) ∨
    (strength Y j < t ∧ t < strength Y i)

theorem distinct {Y : Mat 3} (h : resolved Y) {v : ℝ} (hv : 0 < v) :
    Function.Injective (mass v Y) := by
  apply (LaboratorySpectra.distinct_iff Y hv).mpr
  intro i j eq
  by_contra ne
  have sq (k) : (singular Y k)^2 = strength Y k :=
    Real.sq_sqrt ((posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg k)
  have e : strength Y i = strength Y j := by rw [← sq,← sq,eq]
  obtain ⟨t,left|right⟩ := h i j ne
  · exact (ne_of_lt (left.1.trans left.2)) e
  · exact (ne_of_lt (right.1.trans right.2)) e.symm
end WeakReadings
open WeakReadings

namespace WeakReadings

open NeutralDecay InvisibleMixing

abbrev Direction := ℝ → ℝ → ℝ → Fin 3 → ℝ
def onShell (d : Direction) : Prop :=
  ∀ u φ r, r^2 = d u φ r 0 ^ 2 + d u φ r 1 ^ 2 + d u φ r 2 ^ 2

/-- Equal sampling of the three polarization settings, with
the two momenta opposite in the rest frame. -/
def spin (c r : ℝ) (p : Fin 3 → ℝ) :=
  c^2 * (spinSum (density r (p 0) (p 1) (p 2))
    (density r (-p 0) (-p 1) (-p 2))).re / 3

def events (M c ε : ℝ) (d : Direction) :=
  (∫ u : ℝ in (-1)..1, ∫ φ : ℝ in 0..(2*Real.pi),
    ∫ r in ((M-ε)/2)..((M+ε)/2), spin c r (d u φ r)) /
      (2*M*(2*Real.pi)^2*4*(2*ε))

theorem isotropic {d : Direction} (h : onShell d) (M c ε : ℝ) :
    events M c ε d = window M c ε := by
  have eq (u φ r : ℝ) : spin c r (d u φ r) = averaged c r := by
    rw [spin,angular (h u φ r),average]
    simp [sq]
    ring
  simp only [events,eq,window]

variable {n : ℕ}

def amplitudes (T : Vec n →ₗ[ℂ] Vec n) : Mix n := toEuclideanLin.symm T

theorem unitary {T : Vec n →ₗ[ℂ] Vec n} (h : ∀ x, ‖T x‖ = ‖x‖) :
    (amplitudes T)ᴴ * amplitudes T = 1 :=
  unitary_matrix (⟨T,h⟩ : Vec n →ₗᵢ[ℂ] Vec n)
end WeakReadings
end
end Theory
