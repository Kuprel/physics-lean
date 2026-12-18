import math.DysonEvolution
import math.Holography

/-!
# The time-ordered solution of geodesic deviation

Every continuous real tidal matrix has a unique global separation
matrix and velocity. Their evolution is reversible through caustics.
A mixed Wronskian identity implies reciprocity of the point-source
solutions when the tidal matrix is symmetric.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Raychaudhuri Holography Filter Topology
open scoped Matrix.Norms.Operator

abbrev Screen (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev Data (m : ℕ) := Screen m × Screen m

variable {m : ℕ} (K : ℝ → Screen m)

def generator (t : ℝ) : Data m →L[ℝ] Data m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.2, -(K t * z.1))
    map_add' := by intro x y; simp [mul_add,add_comm]
    map_smul' := by intro r x; simp }

theorem continuous_generator (h : Continuous K) : Continuous (generator K) := by
  apply continuous_clm_apply.mpr
  intro z
  change Continuous (fun t => (z.2, -(K t * z.1)))
  exact continuous_const.prodMk (h.mul continuous_const).neg

private def applyFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E) (s t : ℝ) (x : E) := Dyson.U A s t x

/-- Initial value propagation, also defined when the separation is singular. -/
def evolve (s : ℝ) (z : Data m) (t : ℝ) := applyFlow (generator K) s t z
def J (s : ℝ) (z : Data m) (t : ℝ) := (evolve K s z t).1
def V (s : ℝ) (z : Data m) (t : ℝ) := (evolve K s z t).2

variable [NeZero m] {K} (h : Continuous K)

include h

theorem initial (s : ℝ) (z : Data m) : evolve K s z s = z := by
  exact DFunLike.congr_fun (Dyson.initial s (continuous_generator K h)) z

theorem transport (s t r : ℝ) (z : Data m) :
    evolve K t (evolve K s z t) r = evolve K s z r := by
  exact DFunLike.congr_fun (Dyson.transfer (continuous_generator K h) s t r) z

theorem deviation (s : ℝ) (z : Data m) (t : ℝ) :
    Deviation (J K s z) (V K s z) K t := by
  have d : HasDerivAt (evolve K s z) (V K s z t,-(K t * J K s z t)) t :=
    Dyson.trajectory (continuous_generator K h) s z t
  exact ⟨(ContinuousLinearMap.fst ℝ (Screen m) (Screen m)).hasFDerivAt.comp_hasDerivAt t d,
    (ContinuousLinearMap.snd ℝ (Screen m) (Screen m)).hasFDerivAt.comp_hasDerivAt t d⟩

theorem unique {X Y : ℝ → Screen m} (s t : ℝ) (d : ∀ r, Deviation X Y K r) :
    (X t,Y t) = evolve K s (X s,Y s) t := by
  exact Dyson.solution (continuous_generator K h) (x := fun u => (X u,Y u))
    (fun u => (d u).velocity.prodMk (d u).law) s t

theorem parallel_start (s : ℝ) :
    J K s (1,0) s = 1 ∧ V K s (1,0) s = 0 := by simp [J,V,initial h]

theorem focuses (s : ℝ) :
    HasDerivAt (expansion (J K s (1,0)) (V K s (1,0))) (-(K s).trace) s := by
  have d := raychaudhuri _ _ _ s (deviation h s (1,0) s)
    (by rw [(parallel_start h s).1]; simp)
  simpa [deformation,(parallel_start h s).2] using d

omit h [NeZero m] in
theorem wronskian {X Y A B : ℝ → Screen m} (hK : ∀ t, (K t).IsSymm)
    (hx : ∀ t, Deviation X Y K t) (ha : ∀ t, Deviation A B K t) (s t : ℝ) :
    (X t)ᵀ * B t - (Y t)ᵀ * A t = (X s)ᵀ * B s - (Y s)ᵀ * A s := by
  have d (u : ℝ) : HasDerivAt (fun r => (X r)ᵀ * B r - (Y r)ᵀ * A r) 0 u := by
    have hl := Raychaudhuri.hasDerivAt_mul (hasDerivAt_transpose (hx u).velocity) (ha u).law
    have hr := Raychaudhuri.hasDerivAt_mul (hasDerivAt_transpose (hx u).law) (ha u).velocity
    apply (Holography.hasDerivAt_sub hl hr).congr_deriv
    rw [Matrix.transpose_neg,Matrix.transpose_mul,(hK u).eq]
    noncomm_ring
  exact is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) t s

theorem reciprocal (hs : ∀ t, (K t).IsSymm) (s t : ℝ) :
    (J K s (0,1) t)ᵀ = -J K t (0,1) s := by
  have e := wronskian hs (deviation h s (0,1)) (deviation h t (0,1)) s t
  simpa [J,V,initial h] using e

/-- For any nonsingular instant the parallel beam has no twist, even
if its area has previously passed through zero. -/
theorem no_twist (hs : ∀ t, (K t).IsSymm) (s t : ℝ) (hd : (J K s (1,0) t).det ≠ 0) :
    (deformation (J K s (1,0)) (V K s (1,0)) t).IsSymm := by
  rw [deformation_isSymm_iff _ _ _ hd,
    wronskian hs (deviation h s (1,0)) (deviation h s (1,0)) s t]
  simp [J,V,initial h]

end
end Theory.JacobiEvolution
