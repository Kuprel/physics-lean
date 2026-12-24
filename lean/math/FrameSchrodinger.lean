import math.FrameSlopes

/-!
# A pure mathematical Schrödinger equation for every vector

Use trace zero to fix the scalar ambiguity in the generator determined
by the probabilities. One evolution works simultaneously for all pure
and mixed inputs, with the standard sign convention i ψ' = H ψ.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms SchrodingerMath KadisonWigner Universal
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {n : ℕ} {f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)}
variable {H : Matrix (Fin n) (Fin n) ℂ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem wave_derivative (H : M) (v : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun s => propagator H s *ᵥ v)
      (-(Complex.I • (H *ᵥ (propagator H t *ᵥ v)))) t := by
  let L : M →ₗ[ℝ] (Fin n → ℂ) := {
    toFun A := A *ᵥ v
    map_add' A B := Matrix.add_mulVec A B v
    map_smul' a A := Matrix.smul_mulVec a A v }
  rw [← smul_mulVec,← neg_mulVec,mulVec_mulVec]
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((solves_exp H).2 t)

theorem wave_equation (H : M) (v : Fin n → ℂ) (t : ℝ) :
    Complex.I • deriv (fun s => propagator H s *ᵥ v) t = H *ᵥ (propagator H t *ᵥ v) := by
  rw [(wave_derivative H v t).deriv,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

theorem Generates.on_rays (h : Generates f H) (v : Probe n) (t : ℝ) :
    f t (ray v) = table _ (ketbra (propagator H t *ᵥ v.val) (propagator H t *ᵥ v.val)) := by
  change f t (table _ (ketbra v.val v.val)) = _
  rw [h.acts _ _ (ketbra_mem v.property),conjN_ketbra]

/-- All assumptions refer only to the finite complex frame problem.
Every pure input follows the same vector equation, and all inputs obey
the same commutator equation. The slopes determine the unique choice
of traceless Hermitian generator. -/
theorem frame_schrodinger (hn : 1 ≤ n) {b : Probes n} (h : Motion f) (m : b.Measured f) :
    ∃! H : M, b.Fits f H ∧ Solves H (propagator H) ∧ GroupCurve (propagator H) ∧
      (∀ (v : Fin n → ℂ) t, HasDerivAt (fun s => propagator H s *ᵥ v)
        (-(Complex.I • (H *ᵥ (propagator H t *ᵥ v)))) t) ∧
      (∀ (v : Probe n) t, f t (ray v) =
        table _ (ketbra (propagator H t *ᵥ v.val) (propagator H t *ᵥ v.val))) ∧
      ∀ p, Law p → Conjugates H (decode _ p) (fun t => decode _ (f t p)) := by
  obtain ⟨H,⟨g,ht⟩,_⟩ := (canonical_generator hn b f).mp ⟨h,m⟩
  have fit := (b.fit_iff hn h m).mpr ⟨g,ht⟩
  exact ⟨H,⟨fit,solves_exp H,group_of_selfAdjoint g.hermitian,wave_derivative H,
    g.on_rays,fun _ hp => g.von_neumann hp⟩,fun _ k => b.fits_unique hn k.1 fit⟩

/-- Select the probes before specifying a state or any action. These pure
inputs provide tomography. In `finite_dynamics` they also determine the generator. -/
theorem finite_probes (n : ℕ) :
    ∃ b : Probes n, (∀ i, ray (b.vectors i) ∈ (laws (Fin n)).extremePoints ℝ) ∧
      ∀ p q : ListSpace (Fin n), Law p → Law q →
        (∀ i, p (outcome (b.vectors i)) = q (outcome (b.vectors i))) → p = q := by
  obtain ⟨b⟩ := probes_exist n
  exact ⟨b,fun _ => ray_extreme _,fun _ _ hp hq => b.separate hp hq⟩

/-- All sizes in one closed statement. A single finite choice of vector
probes per size works for all real actions of that size. -/
theorem finite_dynamics (n : ℕ) (hn : 1 ≤ n) :
    ∃ b : Probes n, (∀ i, ray (b.vectors i) ∈ (laws (Fin n)).extremePoints ℝ) ∧
      (∀ p q : ListSpace (Fin n), Law p → Law q →
        (∀ i, p (outcome (b.vectors i)) = q (outcome (b.vectors i))) → p = q) ∧
      ∀ f : ℝ → ListSpace (Fin n) → ListSpace (Fin n),
        Motion f ∧ b.Measured f ↔
          ∃! H : Matrix (Fin n) (Fin n) ℂ,
            Generates f H ∧ b.Fits f H ∧
            ∀ (v : Fin n → ℂ) t, Complex.I • deriv (fun s => propagator H s *ᵥ v) t =
              H *ᵥ (propagator H t *ᵥ v) := by
  obtain ⟨b,ext,sep⟩ := finite_probes n
  refine ⟨b,ext,sep,fun f => ?_⟩
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨H,⟨fit,_⟩,_⟩ := frame_schrodinger hn h m
    exact ⟨H,⟨((b.fit_iff hn h m).mp fit).1,fit,wave_equation H⟩,
      fun _ a => b.fits_unique hn a.2.1 fit⟩
  · rintro ⟨_,⟨g,_⟩,_⟩; exact ⟨g.motion,g.measured b⟩

end
end Theory.FrameTheory
