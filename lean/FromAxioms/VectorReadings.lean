import FromAxioms.PhotonSource
import FromAxioms.LocalInertial
import FromAxioms.PhysicalInputs

/-!
# Two derivatives from shrinking flux comparisons

A reading may initially inspect the entire field profile along each
coordinate line. The shrinking-face rule makes only the slopes relevant
for differentiable profiles. The energy argument uses a common vacuum
offset and one closed spectrum for all two-vector trials.
-/
namespace FromAxioms
noncomputable section
open SourceNode Matrix CoordinateChange Forces LocalInertial PhotonCalibration
  PhotonEnergy PhotonFromStability Filter Topology Set

namespace VectorReadings

abbrev Profile := Fin 4 → ℝ → Mat 4 ℝ
abbrev Probe := Profile → Fin 4 → ℝ

def Skew (F : Profile) := ∀ a t, (F a t)ᵀ = -F a t

def flux (F : Profile) (b : Fin 4) (t : ℝ) :=
  ∑ a, sgn a * (t⁻¹ * (F a t a b - F a 0 a b))

def line (M : Mat 4 ℝ) (N : Fin 4 → Mat 4 ℝ) : Profile :=
  fun a t => M + t • N a

def law (J : Probe) : Law := fun _ _ M N => J (line M N)

def response (J : Probe) (k A : Fin 4 → ℝ) := J (line 0 (planeJet k A))

end VectorReadings
open VectorReadings

/-- Flat, orthonormal frame. The signed difference of opposite face
readings per unit separation approaches the measured current. -/
def SourceNode.A19.flux (J : Probe) : Prop :=
  ∀ F : Profile, Skew F → (∀ a, F a 0 = F 0 0) →
    (∀ a i j, DifferentiableAt ℝ (fun t => F a t i j) 0) →
    ∀ b, Tendsto (VectorReadings.flux F b) (𝓝[≠] 0) (𝓝 (J F b))

/-- An approximate variational comparison, with no trial required to be
an eigenstate or to have an exactly realizable trial energy. -/
structure SourceNode.A22.vectorTrials {G : Type*} (s : G → Set ℝ) (gen : G)
    (vac M g b d u v : ℝ) : Prop where
  heavy : 0 < M
  closed : IsClosed (s gen)
  approach : ∀ x ε, 0 < ε → ∃ e ∈ s gen, e ≤ vac + energy M g b d u v x + ε

namespace VectorReadings
variable {J : Probe}

/-- Even a readout defined on whole profiles is fixed by the first derivatives. -/
theorem first_order (h : A19.flux J) {F : Profile} {N : Fin 4 → Mat 4 ℝ}
    (skew : Skew F) (origin : ∀ a, F a 0 = F 0 0)
    (diff : ∀ a i j, HasDerivAt (fun t => F a t i j) (N a i j) 0) :
    J F = source N := by
  funext b
  apply tendsto_nhds_unique (h F skew origin (fun a i j => (diff a i j).differentiableAt) b)
  unfold flux source
  apply tendsto_finsetSum
  intro a _
  apply tendsto_const_nhds.mul
  simpa only [zero_add, smul_eq_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (diff a a b))

theorem linear_profile (h : A19.flux J) (M : Mat 4 ℝ) (N : Fin 4 → Mat 4 ℝ)
    (hm : Mᵀ = -M) (hn : ∀ a, (N a)ᵀ = -N a) :
    J (line M N) = source N := by
  apply first_order h
  · intro a t
    simp [line,transpose_add,transpose_smul,hm,hn,smul_neg,add_comm]
  · intro a
    simp [line]
  · intro a i j
    simpa [line] using (((hasDerivAt_id' (0:ℝ)).mul_const (N a i j)).const_add (M i j))

theorem calibrated (h : A19.flux J) {R : Type*} [CommRing R] [Algebra ℝ R]
    (δ : Fin 4 → Derivation ℝ R R) (p : R →ₐ[ℝ] ℝ) (x : Fin 4 → R)
    (hx : Coordinates δ x) : Calibrated δ p x (law J) := by
  intro M N hm hn
  simp only [law,LocalInertial.value,LocalInertial.slope δ p x hx]
  exact linear_profile h M N hm hn

/-- Substituting a plane-wave potential gives the two-derivative
Maxwell symbol, with its normalization fixed by the flux comparison. -/
theorem maxwell (h : A19.flux J) : response J = candidate1 1 (-1) := by
  funext k A
  have hn (i : Fin 4) : (planeJet k A i)ᵀ = -planeJet k A i := by
    ext a b
    simp only [planeJet,transpose_apply,of_apply,Matrix.neg_apply]
    ring
  rw [response,linear_profile h 0 _ (by simp) hn]
  funext b
  simpa only [source,planeJet,of_apply,← mul_assoc] using maxwell_field_strength k A b

theorem order (h : A19.flux J) : PhysicalInputs.VectorEquation (response J) 1 (-1) 0 := by
  intro k A i
  rw [maxwell h]
  simp

variable {G : Type*} {s : G → Set ℝ} {gen : G} {vac M g b d u v : ℝ}

/-- Either some reading already lies below the trial threshold, or
approximating it from above puts that threshold in the closed spectrum. -/
theorem attainable (trials : A22.vectorTrials s gen vac M g b d u v) (x : Trial) :
    ∃ e ∈ s gen, e ≤ vac + energy M g b d u v x := by
  let c := vac + energy M g b d u v x
  by_cases h : ∃ e ∈ s gen, e ≤ c
  · exact h
  push Not at h
  refine ⟨c,trials.closed.closure_subset ?_,le_rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨e,he',bound⟩ := trials.approach x (ε/2) (half_pos he)
  refine ⟨e,he',?_⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (h e he'))]
  change e ≤ c + ε/2 at bound
  linarith

/-- The local equation and the variational comparison concern different
experiments. The static light mode still requires a zero light mass. -/
theorem two_derivative_electromagnetism (h : A19.flux J) (floor : A22 s)
    (trials : A22.vectorTrials s gen vac M g b d u v) :
    PhysicalInputs.VectorEquation (response J) 1 (-1) 0 ∧
    (∀ (R : Type) [CommRing R] [Algebra ℝ R] (δ : Fin 4 → Derivation ℝ R R)
      (p : R →ₐ[ℝ] ℝ) (x : Fin 4 → R), Coordinates δ x → Calibrated δ p x (law J)) ∧
    (∀ x, ∃ e ∈ s gen, e ≤ vac + energy M g b d u v x) ∧
    b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 ∧ (lightMode M g b d u v ↔ u = 0) :=
  ⟨order h,fun _ _ _ => calibrated h,attainable trials,
    PhotonSource.coefficients floor gen vac (attainable trials) trials.heavy⟩

/-- Derivative readings realize the flux rule. A half-line spectrum works
both with a vanishing light mass term and with a strictly positive one. -/
theorem example_trials (u : ℝ) (hu : 0 ≤ u) :
    (∃ J, A19.flux J) ∧ A22 (fun _ : Unit => Ici (0:ℝ)) ∧
      A22.vectorTrials (fun _ : Unit => Ici (0:ℝ)) () 0 1 0 (-1) (-0) u 0 := by
  refine ⟨⟨fun F b => ∑ a, sgn a * deriv (fun t => F a t a b) 0,?_⟩,
    fun _ => ⟨0,fun _ hx => hx⟩,one_pos,isClosed_Ici,?_⟩
  · intro F _ _ diff b
    unfold flux
    apply tendsto_finsetSum
    intro a _
    apply tendsto_const_nhds.mul
    simpa only [zero_add,smul_eq_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (diff a a b).hasDerivAt
  · intro x ε he
    have floor := PhotonStability.suffices_for_floor (g := 0) 1 hu (by norm_num)
    refine ⟨0,mem_Ici.mpr le_rfl,?_⟩
    exact add_nonneg (add_nonneg le_rfl (floor _ ⟨x,rfl⟩)) he.le

end VectorReadings
end
end FromAxioms
