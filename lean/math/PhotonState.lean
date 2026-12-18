import math.PhotonReality
import math.VacuumRestriction

/-!
# Hilbert-space reconstruction from real photon tests

The Gram matrix of the emitted modes defines a positive Gaussian state.
Agreement with the polynomial field needs only the real two-point data.
Isometries of this Gram matrix act unitarily on the resulting Hilbert
space. A unitary action on unobserved one-particle modes is unnecessary.
-/
namespace Theory.MaxwellReadings
noncomputable section
open SpinFrame SpinPoincare
open scoped InnerProductSpace

def photonState (D : Detector) : WightmanDomain.Moments realTests :=
  WightmanDomain.gaussian (fun f : realTests => excitation D f)

abbrev model (D : Detector) := (photonState D).representation

variable {D : Detector}

def RealPairing (D : Detector) : Prop :=
  ∀ f k : realTests, ⟪excitation D f,excitation D k⟫_ℂ = D.absorb f (D.emit k)

/-- Equality of two-point data is necessary and sufficient for agreement
of the Hilbert-space and polynomial calculations of all real moments. -/
theorem reconstruction_iff :
    (∀ l, (photonState D).W l = correlation D (l.map Subtype.val)) ↔ RealPairing D := by
  have eq (l : List realTests) : (photonState D).W l =
      FreeField.wick (fun i j : realTests => ⟪excitation D i,excitation D j⟫_ℂ) l :=
    WightmanDomain.gaussian_wick _ l
  constructor
  · intro h f k
    simpa only [eq,List.map_cons,List.map_nil,two,FreeField.wick_two] using h [f,k]
  · intro h l
    rw [eq,wick,FreeField.wick_map]
    exact congrArg (fun B => FreeField.wick B l) (funext fun i => funext (h i))

/-- Positivity holds for every finite complex superposition of real test words. -/
theorem gram_positive (h : RealPairing D) (v : WightmanDomain.Words realTests) :
    let W := fun l : List realTests => correlation D (l.map Subtype.val)
    0 ≤ (WightmanDomain.form W v v).re ∧ (WightmanDomain.form W v v).im = 0 := by
  dsimp only
  rw [← funext (reconstruction_iff.mpr h)]
  exact (photonState D).positive v

theorem nontrivial_state {f : Test} (hf : D.emit f ≠ 0) :
    ∃ u : realTests, 0 < ((photonState D).W [u,u]).re := by
  obtain ⟨u,hu⟩ := real_excitation hf
  refine ⟨u,?_⟩
  rw [photonState,WightmanDomain.gaussian_wick,FreeField.wick_two]
  rw [inner_self_eq_norm_sq_to_K]
  change 0 < ((‖excitation D u‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr hu) 2

private def slot (D : Detector) (p l : List Test) : Test →ₗ[ℂ] ℂ :=
  let u := FieldPolynomials.word D.absorb D.emit p
  let v := FieldPolynomials.word D.absorb D.emit l 1
  (FieldPolynomials.vacuum.toLinearMap.comp u).comp
    ((LinearMap.applyₗ v).comp (strengthField D))

private theorem slot_value (D : Detector) (p l : List Test) (f : Test) :
    correlation D (p ++ f :: l) = slot D p l f := by
  rw [correlation,FieldPolynomials.moment,FieldPolynomials.word_append]
  rfl

theorem multilinear (h : RealPairing D) : WightmanDomain.Multilinear (photonState D) := by
  have eq := reconstruction_iff.mpr h
  constructor
  · intro p l f k
    simp only [eq,List.map_append,List.map_cons,slot_value]
    exact map_add _ f.val k.val
  · intro p l c f
    simp only [eq,List.map_append,List.map_cons,slot_value]
    exact map_smul ((slot D _ _).restrictScalars ℝ) c f.val

/-- The same spacelike commutation test works on the polynomial domain
and the reconstructed dense domain. -/
theorem commute_domains_iff (h : RealPairing D) (f k : realTests) :
    Commute (WightmanDomain.field (model D) f) (WightmanDomain.field (model D) k) ↔
      Commute (strengthField D f) (strengthField D k) := by
  rw [commute_iff,← h f k,← h k f]
  exact WightmanDomain.gaussian_commute_iff (fun u : realTests => excitation D u) f k

/-- A null mode is killed in every correlation and by the reconstructed
operator on its entire common domain. -/
theorem field_zero (h : RealPairing D) (f : realTests) (zero : strengthField D f = 0) :
    WightmanDomain.field (model D) f = 0 := by
  apply WightmanDomain.on_words
  intro l
  simp only [WightmanDomain.field_vector,WightmanDomain.prepend_ket,LinearMap.zero_apply]
  apply Subtype.ext
  apply WightmanDomain.word_ext (model D)
  intro p
  change ⟪_,(model D).j (WightmanDomain.ket (f :: l))⟫_ℂ = ⟪_,(0 : (model D).F)⟫_ℂ
  rw [WightmanDomain.correlation,inner_zero_right,reconstruction_iff.mpr h,
    List.map_append,List.map_cons,slot_value]
  simp [slot,zero]

set_option maxHeartbeats 600000 in
/-- The unitaries act on states in the completion and implement every
ordinary spacetime motion on products in the dense domain. -/
theorem unitary_spacetime (tests : CovariantTests D.change)
    (pair : ∀ (g : Lifted) (f k : realTests),
      ⟪excitation D (D.change g f),excitation D (D.change g k)⟫_ℂ =
      ⟪excitation D f,excitation D k⟫_ℂ) :
    ∃ U : Ordinary →* ((model D).F ≃ₗᵢ[ℂ] (model D).F),
      (∀ a, U a (WightmanDomain.Ω (model D)).val = (WightmanDomain.Ω (model D)).val) ∧
      ∀ (g : Lifted) (l : List realTests),
        U (projection g) ((model D).j (WightmanDomain.ket l)) =
          (model D).j (WightmanDomain.ket (l.map (frameTest tests g))) := by
  obtain ⟨ρ,lifted,_⟩ := tests.descends
  have preserve (a : Ordinary) (f : realTests) : ρ a f.val ∈ realTests := by
    obtain ⟨g,rfl⟩ := SpinPoincare.onto a
    rw [lifted]
    exact (frameTest tests g f).property
  let : MulAction Ordinary realTests := {
    smul a f := ⟨ρ a f.val,preserve a f⟩
    one_smul f := Subtype.ext (show ρ 1 f.val = f.val from by rw [map_one]; rfl)
    mul_smul a b f := Subtype.ext
      (show ρ (a*b) f.val = ρ a (ρ b f.val) from by rw [map_mul]; rfl) }
  have act (g : Lifted) (f : realTests) : projection g • f = frameTest tests g f :=
    Subtype.ext (show ρ (projection g) f.val = D.change g f.val from by rw [lifted])
  obtain ⟨u⟩ := WightmanDomain.gaussian_symmetry (G := Ordinary)
    (fun f : realTests => excitation D f) (by
      intro a f k
      obtain ⟨g,rfl⟩ := SpinPoincare.onto a
      rw [act,act]
      exact pair g f k)
  unfold model photonState
  refine ⟨u.U,u.vacuum,fun g l => ?_⟩
  rw [u.acts,WightmanDomain.transform_ket]
  simp only [act]

/-- The same Gram-preserving action can be recovered from untransformed
real pairings and invariance of just the two-point values. -/
theorem unitary_of_pairs (tests : CovariantTests D.change) (h : RealPairing D)
    (pairs : ∀ (g : Lifted) (f k : realTests),
      correlation D [D.change g f,D.change g k] = correlation D [f,k]) :
    ∃ U : Ordinary →* ((model D).F ≃ₗᵢ[ℂ] (model D).F),
      (∀ a, U a (WightmanDomain.Ω (model D)).val = (WightmanDomain.Ω (model D)).val) ∧
      ∀ (g : Lifted) (l : List realTests),
        U (projection g) ((model D).j (WightmanDomain.ket l)) =
          (model D).j (WightmanDomain.ket (l.map (frameTest tests g))) := by
  apply unitary_spacetime tests
  intro g f k
  have e := pairs g f k
  rw [two,two,← h f k] at e
  exact (h (frameTest tests g f) (frameTest tests g k)).trans e

end
end Theory.MaxwellReadings
