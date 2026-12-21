import math.CylinderDynamics
import math.SingletSector

/-!
# Finite-rank four-point comparison on the cylinder

Use the independent angular and radial mode sums at arbitrary radii,
directions and real times. Every two-in, two-out experiment in these
packets has a nonzero connected term. A second, uncoloured channel
repairs the linear dictionary through the sector of two singlets.
The underlying constituent and scalar packets are free.
-/
namespace Theory.Cylinder.Singlet
noncomputable section
set_option autoImplicit false
open PacketFamily SingletPackets EventGeometry.Feedback HamiltonianDictionary
open scoped InnerProductSpace ComplexConjugate

abbrev Point := ℝ × Site

def shift : Act Point where
  change t i := (t+i.1,i.2)
  zero i := by simp
  add t u i := by simp [add_assoc]

def field (i : Point) : Modes ℕ := phase i.1 • free (drift i.1 i.2)

def scalar (i : Point) : Modes (ℕ × ℕ) := phase i.1 ^ 2 • bulk 0 (drift i.1 i.2)

theorem propagation (i j : Point) :
    ⟪field i,field j⟫_ℂ =
      conj (phase i.1) * (phase j.1 * Cylinder.kernel (drift i.1 i.2) (drift j.1 j.2)) := by
  rw [field,field,inner_smul_left,inner_smul_right,free_inner]

theorem square (i j : Point) : ⟪scalar i,scalar j⟫_ℂ = ⟪field i,field j⟫_ℂ^2 := by
  rw [scalar,scalar,inner_smul_left,inner_smul_right,bulk_inner,propagation,
    map_pow,mul_pow,mul_pow]

theorem stationary : Stationary shift field := by
  constructor
  · intro t i j
    simp only [propagation,shift,drift_add,kernel_shift,phase_sum,map_mul]
    rw [mul_mul_mul_comm,← mul_assoc (conj (phase t)) (phase t),phase_pair,one_mul,
      mul_left_comm]
  intro i j
  simp only [propagation,shift]
  exact continuous_const.mul ((phase_cont.comp (continuous_id'.add continuous_const)).mul
    ((kernel_cont (drift i.1 i.2) j.2).comp (continuous_id'.add continuous_const)))

theorem nonzero (i j : Point) : ⟪field i,field j⟫_ℂ ≠ 0 := by
  have h (x : ℝ) : phase x ≠ 0 := by rw [phase]; exact Complex.exp_ne_zero _
  rw [propagation,Cylinder.kernel]
  exact mul_ne_zero (by simpa using h i.1)
    (mul_ne_zero (h _) (inv_ne_zero (denominator_ne _ _)))

variable {D N : ℕ}

theorem positive (hN : 2 ≤ N) : 0 < N^2-1 := by
  have : 4 ≤ N^2 := by nlinarith
  omega

/-- Even at separated insertions there is no zero of the connected contribution. -/
theorem obstruction (hN : 2 ≤ N) (i j : Fin 2 → Point) :
    ⟪pair (N^2-1) (field ∘ i),pair (N^2-1) (field ∘ j)⟫_ℂ ≠
      UnsolvedTargets.SingletProbe.free (SingletPackets.kernel (field ∘ i) (field ∘ j)) := by
  rw [← sub_ne_zero,connected (positive hN)]
  apply mul_ne_zero (div_ne_zero (by norm_num) (by exact_mod_cast (positive hN).ne'))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (nonzero _ _) (nonzero _ _)) (nonzero _ _))
    (nonzero _ _)

theorem unitary (h : 0 < D) :
    ∃ T : space (collective D scalar field) ≃ₗᵢ[ℂ] space (coloured D field),
      (∀ p, T (state (collective D scalar field) p) = state (coloured D field) p) ∧
      Conjugates (Stone.generator (flow (stationary_collective h stationary square)))
        (Stone.generator (flow (stationary_coloured h stationary))) T ∧
      ∀ p, ∀ J : Pulse (Prep Point), amplitude (stationary_collective h stationary square) p J =
        amplitude (stationary_coloured h stationary) p J :=
  sector_unitary h stationary square

theorem normalization (h : 0 < D) :
    amplitude (stationary_collective h stationary square) none (silent (Prep Point)) = 1 ∧
    amplitude (stationary_coloured h stationary) none (silent (Prep Point)) = 1 :=
  no_drive h stationary square

theorem dictionary (hN : 2 ≤ N) :
    let D := N^2-1
    UnsolvedTargets.duality (state (collective D scalar field) none) (state (coloured D field) none)
      (action (flow (stationary_collective (positive hN) stationary square)))
      (action (flow (stationary_coloured (positive hN) stationary)))
      (fun i => transition (collective D scalar field) i)
      (fun i => transition (coloured D field) i)
      (amplitude (stationary_collective (positive hN) stationary square) none)
      (amplitude (stationary_coloured (positive hN) stationary) none) :=
  sector_duality (positive hN) stationary square

end
end Theory.Cylinder.Singlet
