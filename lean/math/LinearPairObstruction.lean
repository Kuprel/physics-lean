import math.PairDictionary
import math.PairLadder

/-!
# Why a constant multiple of free creation fails

The first two steps from the vacuum already obstruct every linear
isometry implementing a constant multiple of an elementary boson.
The obstruction does not depend on the choice of energy basis.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis BosonLevels FieldGraph
variable {n : ℕ} [NeZero n] (h : 2 ≤ n)

def modeState (k : ℕ) := fromTower n (basis (config h k))

theorem mode_norm (k : ℕ) : ‖modeState h k‖ = 1 := by
  rw [modeState,LinearIsometryEquiv.norm_map]
  exact BosonLevels.orthonormal.1 _

theorem mode_step (k : ℕ) :
    (modeState h k,amplitude h k • modeState h (k+1)) ∈ (field matrixState (up h)).graph := by
  rw [modeState,modeState,← map_smul]
  exact (fields_match h true _ _).mp ((weights h).created (config h k))

omit [NeZero n] in
theorem amplitude_norm (k : ℕ) : ‖amplitude h k‖^2 = ladderStep n k := by
  rw [amplitude,Complex.norm_real,Real.norm_eq_abs,sq_abs,rate,
    Real.sq_sqrt (step_pos h _).le,step,pairs,energy,ladderStep]
  push_cast
  ring

theorem forced_moments (x y : MatrixSpace n)
    (a : (empty n,x) ∈ (field matrixState (up h)).graph)
    (b : (x,y) ∈ (field matrixState (up h)).graph) :
    ‖x‖^2 = 2 * (adjointDim n:ℝ) ∧
    ‖y‖^2 - 2 * (‖x‖^2)^2 = 16 * (adjointDim n:ℝ) := by
  let q := field matrixState (up h)
  have e : x = amplitude h 0 • modeState h 1 :=
    q.mem_graph_snd_inj a (mode_step h 0) (on_empty n).symm
  have r := q.graph.smul_mem (amplitude h 0) (mode_step h 1)
  rw [Prod.smul_mk] at r
  have f : y = amplitude h 0 • amplitude h 1 • modeState h 2 :=
    q.mem_graph_snd_inj b r e
  rw [f,e,norm_smul,norm_smul,norm_smul,mode_norm,mode_norm,mul_one,mul_one,
    mul_pow,amplitude_norm,amplitude_norm]
  norm_num [ladderStep]
  ring

/-- Allow any Hilbert space of inputs, any isometric embedding and
any complex scale. Only the first two steps need be preserved. -/
theorem no_free_creation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →ₗᵢ[ℂ] MatrixSpace n) (Ω u v : E) (c : ℂ) (vac : U Ω = empty n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (first : (U Ω,U (c • u)) ∈ (field matrixState (up h)).graph) :
    (U u,U ((c * Real.sqrt 2) • v)) ∉ (field matrixState (up h)).graph := by
  intro second
  rw [vac] at first
  have b := (field matrixState (up h)).graph.smul_mem c second
  rw [Prod.smul_mk,← map_smul,← map_smul] at b
  have p := (forced_moments h _ _ first b).2
  rw [U.norm_map,U.norm_map,norm_smul,norm_smul,norm_smul,norm_mul,hu,hv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)] at p
  have d : (3:ℝ) ≤ adjointDim n := by exact_mod_cast dim_min h
  linarith

end
end Theory.MatrixOscillator.PairMode
