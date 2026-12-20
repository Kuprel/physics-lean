import math.OscillatorUnitary
import math.SingletRotation
import math.HamiltonianDictionary

/-!
# Independent time evolutions on the two oscillator sectors

The matrix energy is total occupation. The particle energy is total
occupation minus n(n−1)/2. Restrict the corresponding diagonal unitary
groups to their closed sectors and compare their Stone generators,
including the entire domains.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open QuantumField CompletedFock ClosedImage InvariantFlow

theorem stable_image {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup V] [Module ℂ V] (F : Stone.Flow E) (j : V →ₗ[ℂ] E)
    (h : ∀ t v, ∃ w, F.U t (j v) = j w) : Stable F (space j) := by
  intro t x
  have sub : closure (LinearMap.range j : Set E) ⊆ (F.U t) ⁻¹' (space j : Set E) := by
    apply closure_minimal _ ((LinearMap.range j).isClosed_topologicalClosure.preimage
      (F.U t).continuous)
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,e⟩ := h t v
    exact (LinearMap.range j).le_topologicalClosure ⟨w,e.symm⟩
  exact sub x.property

variable {n : ℕ}

def turn (t : ℝ) (f : singlets n) : singlets n :=
  ⟨dilate (phase (-t)) f.val, dilate_mem _ f.property⟩

theorem on_matrix (t : ℝ) (f : singlets n) :
    (evolution (Entry n) 0).U t (matrixIn n f) = matrixIn n (turn t f) :=
  evolution_matrix t f.val

theorem on_particle (t : ℝ) (f : singlets n) :
    (evolution (Fin n) (ground n)).U t (particleIn n (correspondence n f)) =
      particleIn n (correspondence n (turn t f)) := by
  change (evolution (Fin n) (ground n)).U t (unitFactor n • embed (radial f.val)) =
    unitFactor n • embed (radial (dilate _ f.val))
  rw [map_smul, evolution_radial]

theorem stable_matrix (n : ℕ) : Stable (evolution (Entry n) 0) (space (matrixIn n)) :=
  stable_image _ _ (fun t f => ⟨_,on_matrix t f⟩)

theorem stable_particle (n : ℕ) :
    Stable (evolution (Fin n) (ground n)) (space (particleIn n)) := by
  apply stable_image
  intro t p
  obtain ⟨f,rfl⟩ := (correspondence n).surjective p
  exact ⟨_,on_particle t f⟩

def matrixFlow (n : ℕ) : Stone.Flow (MatrixSpace n) :=
  InvariantFlow.restrict (stable_matrix n)

def particleFlow (n : ℕ) : Stone.Flow (ParticleSpace n) :=
  InvariantFlow.restrict (stable_particle n)

theorem flow_matrix (t : ℝ) (f : singlets n) :
    (matrixFlow n).U t (matrixVector n f) = matrixVector n (turn t f) :=
  Subtype.ext (on_matrix t f)

theorem flow_particle (t : ℝ) (f : singlets n) :
    (particleFlow n).U t (particleVector n (correspondence n f)) =
      particleVector n (correspondence n (turn t f)) :=
  Subtype.ext (on_particle t f)

theorem time (t : ℝ) (x : MatrixSpace n) :
    unitary n ((matrixFlow n).U t x) = (particleFlow n).U t (unitary n x) := by
  have e := (matrix_dense n).equalizer
    ((unitary n).continuous.comp ((matrixFlow n).U t).continuous)
    (((particleFlow n).U t).continuous.comp (unitary n).continuous)
    (funext fun f => by simp only [Function.comp_apply, flow_matrix, unitary_apply, flow_particle])
  exact congrFun e x

theorem generators (n : ℕ) :
    HamiltonianDictionary.Conjugates (Stone.generator (matrixFlow n))
      (Stone.generator (particleFlow n)) (unitary n) :=
  HamiltonianDictionary.transport time

theorem fixed_empty (n : ℕ) (t : ℝ) : (matrixFlow n).U t (empty n) = empty n := by
  rw [empty, flow_matrix]
  exact congrArg (matrixVector n) (Subtype.ext (map_one _))

theorem fixed_filled (n : ℕ) (t : ℝ) : (particleFlow n).U t (filled n) = filled n := by
  rw [← vacuum_map, ← time, fixed_empty]

end
end Theory.MatrixOscillator
