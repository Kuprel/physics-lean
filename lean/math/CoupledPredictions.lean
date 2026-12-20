import math.CoupledDynamics

/-!
# Predicting other quantum transitions from the reports

The measured states are displacements of one Gaussian from one common
launch. Predictions below allow any two states and any two observed
events. No choice of a force outside the interval or a unitary phase
can change these probabilities.
-/

namespace Theory.JacobiEvolution.Coupled
noncomputable section
open Weyl Weyl.Model WithLp Set
open scoped Matrix.Norms.Operator InnerProductSpace

variable {m : ℕ} [NeZero m] {E : Type*} {r : Fin m} {P : E → Report m}
  {F G : Tidal m} {τ σ : E → ℝ}

/-- The classical transport from preparation, expressed using the four
matrix blocks recovered from the reports. -/
def transfer (r : Fin m) (P : E → Report m) (t : ℝ) (z : Phase m) : Phase m :=
  point ((leftBlock r P t).toEuclideanLin z.fst) ((deriv (leftBlock r P) t).toEuclideanLin z.fst)
  + point ((rightBlock r P t).toEuclideanLin z.snd) ((deriv (rightBlock r P) t).toEuclideanLin z.snd)

theorem Describes.transfer_eq (h : Describes r P F τ) {t : ℝ} (ht : t ∈ range τ)
    (z : Phase m) : transfer r P t z = motion 1 F.cont 0 t z := by
  have p := parallel_motion F.cont (r := 1) one_ne_zero 0 t z.fst
  have a := angular_motion F.cont (r := 1) one_ne_zero 0 t z.snd
  simp only [one_smul] at p a
  have e : point z.fst 0 + point 0 z.snd = z := by
    apply ofLp_injective 2
    simp [point]
    rfl
  erw [transfer,(h.left_eq ht).eq_of_nhds,(h.right_eq ht).eq_of_nhds,
    (h.left_rate ht).eq_of_nhds,(h.right_rate ht).eq_of_nhds,A,B,C,D,← p,← a,← map_add,e]

theorem motion_unique (f : Describes r P F τ) (g : Describes r P G σ) (e b : E) :
    motion 1 F.cont (τ e) (τ b) = motion 1 G.cont (σ e) (σ b) := by
  have eq : σ = τ := g.elapsed.symm.trans f.elapsed
  subst σ
  have same (a : E) (z : Phase m) :
      motion 1 F.cont 0 (τ a) z = motion 1 G.cont 0 (τ a) z :=
    (f.transfer_eq (mem_range_self a) z).symm.trans (g.transfer_eq (mem_range_self a) z)
  have cf := canonical_motion 1 F.cont F.symm
  have cg := canonical_motion 1 G.cont G.symm
  ext z : 1
  obtain ⟨u,rfl⟩ := (motion 1 F.cont 0 (τ e)).surjective z
  rw [cf.compose,same e,cg.compose,same b]

/-- Equality for arbitrary implementations, input states and output
states. Unit vectors give the Born probabilities. -/
theorem transition_unique (f : Describes r P F τ) (g : Describes r P G σ)
    {U V : Operators (Packet m)}
    (hu : Quantizes (system (Axis m)) (motion 1 F.cont) U)
    (hv : Quantizes (system (Axis m)) (motion 1 G.cont) V)
    (e b : E) (u v : Packet m) :
    ‖⟪v,U (τ e) (τ b) u⟫_ℂ‖^2 = ‖⟪v,V (σ e) (σ b) u⟫_ℂ‖^2 := by
  have : Nontrivial (Packet m) := nontrivial_of_ne (packet m) 0
    (fun h => by simpa [h] using packet_unit m)
  have a := hv.implement (σ e) (σ b)
  rw [← motion_unique f g e b] at a
  obtain ⟨c,hc,h⟩ := (system (Axis m)).phase_unique regular irreducible
    ((canonical_motion 1 F.cont F.symm).symplectic (τ e) (τ b)) (hu.implement (τ e) (τ b)) a
  rw [h,inner_smul_right,norm_mul,hc,one_mul]

/-- The complete table of two-event transition probabilities, including
experiments not used in reconstruction. -/
def predictions (F : Tidal m) (τ : E → ℝ) (e b : E) (u v : Packet m) : ℝ :=
  ‖⟪v,F.propagator (τ e) (τ b) u⟫_ℂ‖^2

theorem predictions_unique (f : Describes r P F τ) (g : Describes r P G σ) :
    predictions F τ = predictions G σ :=
  funext fun e => funext fun b => funext fun u => funext fun v =>
    transition_unique f g F.implements G.implements e b u v

theorem predict_iff : Compatible r P ↔
    ∃! pred, ∃ F τ, Describes r P F τ ∧ predictions F τ = pred := by
  constructor
  · intro d
    obtain ⟨τ,⟨F,f⟩,_⟩ := coupled_iff.mp d
    refine ⟨predictions F τ,⟨F,τ,f,rfl⟩,?_⟩
    rintro _ ⟨G,σ,g,rfl⟩
    exact predictions_unique g f
  · rintro ⟨_,⟨_,_,h,_⟩,_⟩
    exact h.compatible

end
end Theory.JacobiEvolution.Coupled
