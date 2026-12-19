import math.ControlOrientation
import math.FaceGeneration

/-!
# Transitive motion generates every one-bit gate

Moving one coordinate ray to its orthogonal complement supplies
a traceless unitary. Up to phase this is reflection about a ray.
Transitivity and the inverse transport give all such reflections.
Two reflections implement any pair of opposite phases.
-/
namespace Theory.BitTurns
noncomputable section
open Matrix QuantumOperations ModelOperations KadisonWigner UnitaryActions
open StateAutomorphisms ControlOrientation RayPermutations PhasePairs

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
variable {U V W : M} {O : Operations (Space 2)}

def reflect (P : M) := P + P - 1

theorem conjugate (hu : Uᴴ * U = 1) (P : M) :
    conjN U (reflect P) = reflect (conjN U P) := by
  rw [reflect,map_sub,map_add,conjN_apply U 1,mul_one,mul_eq_one_comm.mp hu,reflect]

theorem reflection (hu : Uᴴ * U = 1) (zero : U.trace = 0) :
    ∃ P ∈ (densities (Fin 2)).extremePoints ℝ, turn U = turn (reflect P) := by
  obtain ⟨W,d,hw,hd,rfl⟩ := PhasePairs.spectral hu
  rw [conj_trace hw,Matrix.trace_fin_two,diagonal_apply_eq,diagonal_apply_eq] at zero
  have neg : d 1 = -d 0 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans zero)
  have eq : diagonal d = d 0 • reflect (basisP (0 : Fin 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflect,basisP_eq,neg]
  have phase : conjN W (diagonal d) = d 0 • reflect (conjN W (basisP 0)) := by
    rw [eq,← conjugate hw,conjN_apply,conjN_apply,mul_smul_comm,smul_mul_assoc]
  exact ⟨_,pure_ray hw 0,by rw [phase,turn_phase (hd 0)]⟩

theorem traceless (hu : Uᴴ * U = 1) (move : conjN U (basisP 0) = basisP 1) :
    U.trace = 0 := by
  have t := permutation (Equiv.swap (0 : Fin 2) 1)
  have h : ∀ l : Fin 2, l ≠ 1 →
      conjN U (basisP l) = conjN ((Equiv.swap (0 : Fin 2) 1)⁻¹.permMatrix ℂ) (basisP l) := by
    intro l ne
    rw [t.ray]
    fin_cases l
    · simpa using move
    · exact (ne rfl).elim
  have back : conjN U (basisP 1) = basisP 0 := by
    rw [RayPermutations.complete hu t.unitary 1 h 1,t.ray,Equiv.swap_apply_right]
  rw [trace_fin_two,entry_zero hu move (by decide : (0 : Fin 2) ≠ 1),
    entry_zero hu back (by decide : (1 : Fin 2) ≠ 0),add_zero]

theorem reflections (move : Motion O) (P : M) (hp : P ∈ (densities (Fin 2)).extremePoints ℝ) :
    turn (reflect P) ∈ O.changes := by
  obtain ⟨A,a,ha,_,act⟩ := move _ (basis_ray 0) _ (basis_ray 1)
  obtain ⟨Q,hq,eq⟩ := reflection a (traceless a act)
  obtain ⟨B,b,hb,hc,e⟩ := move _ hq P hp
  have h := O.changes.mul_mem (O.changes.mul_mem hb ha) hc
  rw [eq,← turn_mul,← turn_mul,← conjN_apply,conjugate b,e] at h
  exact h

theorem every_traceless (move : Motion O) (hu : Uᴴ * U = 1) (zero : U.trace = 0) :
    turn U ∈ O.changes := by
  obtain ⟨P,hp,e⟩ := reflection hu zero
  rw [e]
  exact reflections move _ hp

/-- In any basis, multiply a diagonal turn by the coordinate
exchange. Both factors of the resulting decomposition have trace zero. -/
theorem diagonal_gate (move : Motion O) (hw : Wᴴ * W = 1)
    {d : Fin 2 → ℂ} (hd : ∀ l, ‖d l‖ = 1) : allows O W (diagonal d) := by
  let π := Equiv.swap (0 : Fin 2) 1
  let S : M := π⁻¹.permMatrix ℂ
  have s : Moves S π := permutation π
  have ls := (BlockGeneration.diagonal_moves hd).mul s
  have left : allows O W (diagonal d * S) := by
    apply every_traceless move (FaceGeneration.conjugate hw ls.unitary)
    rw [conj_trace hw]
    apply traceless ls.unitary
    simpa [π] using ls.ray 0
  have right : allows O W Sᴴ := by
    apply every_traceless move (FaceGeneration.conjugate hw (adj_unitary s.unitary))
    rw [conj_trace hw,trace_conjTranspose,traceless s.unitary (by simpa [π] using s.ray 0),
      star_zero]
  have h := left.mul right hw
  rwa [Matrix.mul_assoc,mul_eq_one_comm.mp s.unitary,mul_one] at h

theorem generate (move : Motion O) : (family 2).changes ≤ O.changes := by
  rintro _ ⟨U,hu,rfl⟩
  obtain ⟨W,d,hw,hd,rfl⟩ := PhasePairs.spectral hu
  exact diagonal_gate move hw hd

end
end Theory.BitTurns
