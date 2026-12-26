import math.LabInterference
import math.ObserverSpectrum

/-!
# Spin and statistics from controlled local dynamics

Use finite reversible operations as the lab inputs. A pair field and
its adjoint supply the two skew generators of local pulses. No
approximation in operator norm, direct test of a field, or knowledge
of a common exchange factor is needed. The availability of these
local interactions on two copies and of their coherent controls is
a physical restriction on the theory.
-/
namespace Theory.PulseStatistics
open Filter Topology TensorProduct LabInterference LocalPairs ModelOperations
  InteractingStatistics ObserverSpectrum
noncomputable section

section Pulses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Gates (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Set (E ≃ₗ[ℂ] E)

def maps (S : Gates E) := (fun U : E ≃ₗ[ℂ] E => U.toLinearMap) '' S

def pulse (S : Gates E) (A : Module.End ℂ E) :=
  ∃ U : ℝ → (E ≃ₗ[ℂ] E), (∀ t, U t ∈ S) ∧ U 0 = LinearEquiv.refl ℂ E ∧
    ∀ x y : E, HasDerivAt (fun t => inner ℂ x (U t y)) (inner ℂ x (A y)) 0

theorem derivative {S : Gates E} {A : Module.End ℂ E} (p : pulse S A) :
    generates (maps S) A := by
  obtain ⟨U,hU,_,h⟩ := p
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change t n ≠ 0; unfold t; positivity⟩
  refine ⟨fun n => ((t n:ℂ)⁻¹) • ((U (t n)).toLinearMap - (U 0).toLinearMap),?_,?_⟩
  · intro n
    have hu (s : ℝ) : (U s).toLinearMap ∈ Submodule.span ℂ (maps S) :=
      Submodule.subset_span ⟨_,hU s,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hu _) (hu _))
  · intro x y
    simpa only [Function.comp_def,zero_add,LinearMap.smul_apply,LinearMap.sub_apply,
      LinearEquiv.coe_toLinearMap,inner_smul_right,inner_sub_right,Complex.real_smul,
      Complex.ofReal_inv] using (h x y).tendsto_slope_zero.comp ht

/-- A pair can be reconstructed from the first variations of two
reversible pulses, including for an unbounded common-domain field. -/
theorem recover {S : Gates E} {A C : Module.End ℂ E}
    (one : pulse S (A-C)) (two : pulse S (Complex.I • (A+C))) :
    generates (maps S) A := by
  obtain ⟨a,ha,la⟩ := derivative one
  obtain ⟨b,hb,lb⟩ := derivative two
  refine ⟨fun n => (1/2:ℂ) • (a n - Complex.I • b n),
    fun n => Submodule.smul_mem _ _ (Submodule.sub_mem _ (ha n)
      (Submodule.smul_mem _ _ (hb n))),?_⟩
  intro x y
  have h := ((la x y).sub ((lb x y).const_mul Complex.I)).const_mul (1/2:ℂ)
  have e : (1/2:ℂ) * (inner ℂ x ((A-C) y) -
      Complex.I * inner ℂ x ((Complex.I • (A+C)) y)) = inner ℂ x (A y) := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,inner_sub_right,
      inner_smul_right,inner_add_right,← mul_assoc,Complex.I_mul_I]
    ring
  rw [e] at h
  simpa only [LinearMap.smul_apply,LinearMap.sub_apply,inner_smul_right,inner_sub_right]
    using h

end Pulses

variable {ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (φ : InteractingStatistics.Field ι F H n)

/-- The two real pulse directions for a possibly non-Hermitian field product. The gates map the algebraic tensor
square of `H` onto itself. Only the reversible dynamics is locally controlled. -/
structure Controls where
  ops : F → F → Gates (H ⊗[ℂ] H)
  unitary : ∀ f g, ∀ U ∈ ops f g, preserves U
  couple : ∀ i j f g,
    let A := pair φ i j f g
    let C := pair φ (φ.adj i) (φ.adj j) (φ.conj f) (φ.conj g)
    pulse (ops f g) (A-C) ∧ pulse (ops f g) (Complex.I • (A+C))

variable (K : Controls φ)

def lab : Lab φ where
  ops := K.ops
  tests := fun f g => maps (K.ops f g)
  isometry := K.unitary
  control := fun i j f g => recover (K.couple i j f g).1 (K.couple i j f g).2
  readout := fun i j f g => recover (K.couple i j f g).1 (K.couple i j f g).2

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Port O)

/-- causal locality for ordinary binary probabilities with spacelike separated
supports. The test in the second lab is phase controlled. -/
def no_disturbance :=
  ∀ f a g b, φ.sep f g → φ.sep a b → φ.sep f b → φ.sep a g →
    ∀ U ∈ K.ops f a, ∀ V ∈ K.ops g b, independent D U V

theorem causal_lab (h : no_disturbance φ K D) : causal φ (lab φ K) := by
  rintro f a g b hfg hab hfb hag U hu _ ⟨V,hv,rfl⟩
  exact no_signal D (K.unitary _ _ U hu) (K.unitary _ _ V hv)
    (h f a g b hfg hab hfb hag U hu V hv)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℂ F]
    (M : Multiplet ι F H E n)

theorem general_spin_statistics (P : Controls (field M)) (T : Translations (field M))
    (s2 : no_disturbance (field M) P D)
    (ha : ∀ i, M.adj (M.adj i) = i)
    (hu : ∀ i, M.up (M.adj i) = M.up i) (hd : ∀ i, M.down (M.adj i) = M.down i)
    (active : ∃ i v, M.X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests (field M) i))
    (i j : ι) (f g : F) (sep : M.sep f g) :
    (Even n → M.X i f * M.X j g = M.X j g * M.X i f) ∧
    (Odd n → M.X i f * M.X j g = -(M.X j g * M.X i f)) :=
  ObserverSpectrum.general_spin_statistics M (lab _ P) T (causal_lab _ P D s2)
    ha hu hd active i j f g sep

end
end Theory.PulseStatistics
