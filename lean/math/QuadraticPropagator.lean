import math.QuadraticPath

/-!
# Nonautonomous unitary propagation for finite bilocal sources

At different times the modes may move and the insertions need not
commute. The common estimate applies to every ordered string of
generators, including strings evaluated at unrelated times.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators WordWeights Galerkin Filter Topology
open SingletMinor (Slots)
open scoped InnerProductSpace

variable {H I K Λ : Type} [Fintype Λ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {x : I → H} {f : Prep I → K} (m : Model t x f) (J : Path x Λ)

theorem Model.mixed_bound {C : ℝ} (d : ∀ s, size (J.legs s) (J.amplitude s) x ≤ C)
    (q : List ℝ) : Bound x (input f) (chain (m.test J) q) q.length (C ^ q.length) := by
  have a := (nonneg_size _ _ _).trans (d 0)
  induction q with
  | nil =>
    intro k p
    rw [chain,Module.End.one_apply,List.length_nil,pow_zero,mul_one]
    exact base m.realizes m.contraction p
  | cons s q ih =>
    intro k p
    rw [chain,Module.End.mul_apply,Model.test,LinearMap.smul_apply,
      lifted _ _ m.total m.realizes,map_smul,norm_smul,Complex.norm_I,one_mul,
      List.length_cons,pow_succ]
    refine (one_step (J.legs s) (J.amplitude s) ih (pow_nonneg a _) m.contraction p).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d s) (pow_nonneg a _))
        (positive _).le) (nonneg _ _)

theorem Model.uniform_tests : UniformTests (m.test J) := by
  obtain ⟨C,d⟩ := J.bounded
  have a := (nonneg_size _ _ _).trans (d 0)
  refine ⟨radius C,radius_pos a,Set.range (input f),?_,?_⟩
  · intro z h
    apply m.total
    intro i
    have w : ⟪z,f i⟫_ℂ = 0 := h (input f i) ⟨i,rfl⟩
    rw [← inner_conj_symm,w,map_zero]
  rintro _ ⟨⟨k,p⟩,rfl⟩
  refine ⟨fun n => scale (k+n) * C^n * weight x p,fun q => m.mixed_bound J d q p,?_⟩
  have r := radius_pos a
  have z := (summable_geometric_of_lt_one (by positivity) (control a)).mul_right
    (growth k * weight x p)
  apply Summable.tendsto_atTop_zero
  refine Summable.of_nonneg_of_le ?_ ?_ z
  · intro n
    have v := nonneg x p
    unfold AnalyticOrbit.coeff scale
    positivity
  intro n
  simpa only [Nat.add_zero,pow_zero,mul_one] using majorant a (nonneg x p) k n 0

variable [CompleteSpace K]

theorem Model.system : System (m.test J) := by
  refine ⟨m.law J,?_,m.uniform_tests J⟩
  have d := dense m.total f
  rw [domain] at d
  exact d

def Model.propagator (s u : ℝ) : K ≃ₗᵢ[ℂ] K := (m.system J).evolve s u

theorem Model.solves (s : ℝ) (y : K) :
    ∃! ψ : ℝ → K, ψ s = y ∧ Weak (m.test J) ψ ∧ Bounded ψ := by
  let p := m.system J
  exact ⟨p.motion s y,⟨p.initial s y,p.weak s y,p.bounded s y⟩,
    fun _ h => p.identify s h.2.1 h.2.2 h.1⟩

theorem Model.cocycle (s u v : ℝ) (y : K) :
    m.propagator J u v (m.propagator J s u y) = m.propagator J s v y :=
  (m.system J).composable s u v y

theorem Model.trace (s : ℝ) (y : K) (p : Prep I) (r : ℝ) :
    HasDerivAt (fun b => ⟪m.propagator J s b y,f p⟫_ℂ)
      (Complex.I * ⟪m.propagator J s r y,insertions (J.legs r) (J.amplitude r) t x f p⟫_ℂ) r := by
  have h := (m.system J).weak s y (input f p) r
  rw [m.on_word,inner_smul_right] at h
  exact h

end
end Theory.QuadraticWords
