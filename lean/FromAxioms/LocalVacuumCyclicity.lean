import FromAxioms.SpectralPrimitive
import FromAxioms.TranslationSpectrum
import FromAxioms.PhysicalSources

/-!
# Reeh–Schlieder for bounded local operations

Use a smaller region inside the chosen open set. Small successive
translations of a finite product of its operations still fit in the
chosen region. Arbitrary translates generate a total family globally
(weak additivity and global cyclicity). Positive energy propagates the
small-translation test to arbitrary relative translations, one at a
time. No cyclicity for the chosen region is postulated.
-/
namespace FromAxioms.LocalVacuumCyclicity
noncomputable section
open MeasureTheory Filter Topology CyclicIsometry TranslationSpectrum SpectralCharacters
open scoped InnerProductSpace ComplexConjugate

variable {P H B I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]
  [BorelSpace P] [SecondCountableTopology P] [CompleteSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (D : Data P H) (direction : B → StrongDual ℝ P)

def Spectrum : Prop := ∀ b x, ∀ᵐ p ∂D.μ x, 0 ≤ direction b p

omit [BorelSpace P] [SecondCountableTopology P] [CompleteSpace P] [CompleteSpace H] in
/-- A22 is per generator. The extra replication property compares every
copy count to that same generator, with a fixed vacuum offset. -/
theorem spectrum_of_copies {G : Type*} (s : G → Set ℝ) (bound : SourceNode.A22 s)
    (g : B → G) (vac : B → ℝ)
    (copies : ∀ b x, ∀ᵐ p ∂D.μ x, ∀ n : ℕ,
      ∃ e ∈ s (g b), e ≤ vac b + n * direction b p) :
    Spectrum D direction := by
  intro b x
  obtain ⟨L,hL⟩ := bound (g b)
  filter_upwards [copies b x] with p hp
  by_contra! hn
  obtain ⟨n,h⟩ := exists_nat_gt ((vac b-L) / (-direction b p))
  obtain ⟨e,he,ha⟩ := hp n
  linarith [(div_lt_iff₀ (neg_pos.mpr hn)).mp h, show L ≤ e from hL he]

/-- Extract a scalar spectral coefficient for an arbitrary linear probe. -/
theorem propagate (pos : Spectrum D direction) (b : B) (x : H) (l : StrongDual ℂ H)
    (small : ∀ᶠ t : ℝ in 𝓝 0, l (D.T (t • direction b) x) = 0) :
    ∀ t : ℝ, l (D.T (t • direction b) x) = 0 := by
  obtain ⟨F,hF,_,_⟩ := D.cyclic x
  let q := l.comp F.toContinuousLinearMap
  let v := (InnerProductSpace.toDual ℂ _).symm q
  have hv : InnerProductSpace.toDual ℂ _ v = q :=
    (InnerProductSpace.toDual ℂ _).apply_symm_apply _
  have hi : Integrable (fun p => conj (v p)) (D.μ x) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Lp.memLp v).integrable (by norm_num))
  have eq (t : ℝ) : l (D.T (t • direction b) x) =
      SpectralPrimitive.value (D.μ x) (direction b) (fun p => conj (v p)) t := by
    rw [← hF]
    change q (vec _ _) = _
    rw [← hv,InnerProductSpace.toDual_apply_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [vec_ae (μ := D.μ x) (t • direction b)] with p hp
    rw [hp,RCLike.inner_apply',SpectralCharacters.e,SpectralPrimitive.wave]
    simp only [smul_apply,smul_eq_mul,Complex.ofReal_mul]
    congr 2
    ring
  simp_rw [eq] at small ⊢
  exact SpectralPrimitive.continuation hi (direction b).continuous.measurable (pos b x) small

variable (A : I → H →L[ℂ] H) (Ω : H)

def product : List (B × I) → (ℕ → ℝ) → H
  | [], _ => Ω
  | (b,i)::w, t => D.T (t 0 • direction b) (A i (product w (fun n => t (n+1))))

theorem propagate_product (pos : Spectrum D direction) (w : List (B × I))
    (l : StrongDual ℂ H) {δ : ℝ} (hd : 0 < δ)
    (small : ∀ t : ℕ → ℝ, (∀ n, |t n| < δ) → l (product D direction A Ω w t) = 0) :
    ∀ t, l (product D direction A Ω w t) = 0 := by
  induction w generalizing l with
  | nil => exact fun _ => small (fun _ => 0) (fun _ => by simpa using hd)
  | cons bi w ih =>
    obtain ⟨b,i⟩ := bi
    intro t
    let m := l.comp (((D.T (t 0 • direction b)).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (A i))
    apply ih m _ (fun n => t (n+1))
    intro v hv
    apply propagate D direction pos b (A i (product D direction A Ω w v)) l _ (t 0)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with r hr
    let u : ℕ → ℝ := fun n => Nat.casesOn n r v
    have hu (n : ℕ) : |u n| < δ := by
      cases n with
      | zero => simpa [u,Metric.mem_ball] using hr
      | succ n => exact hv n
    exact small u hu


/-- The small-neighborhood requirement is only for each fixed finite
word. Its size may decrease with the number and choice of operators. -/
def Fits {J : Type*} (localOps : J → H →L[ℂ] H) :=
  ∀ w, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ → ℝ, (∀ n, |t n| < δ) →
    ∃ j, product D direction A Ω w t = localOps j Ω

def Generates : Prop :=
  Total (fun q : List (B × I) × (ℕ → ℝ) => product D direction A Ω q.1 q.2)

variable {J : Type*} (localOps : J → H →L[ℂ] H)

theorem cyclic (pos : Spectrum D direction) (global : Generates D direction A Ω)
    (localize : Fits D direction A Ω localOps) :
    Total (fun j => localOps j Ω) := by
  intro x hx
  apply global
  rintro ⟨w,t⟩
  obtain ⟨δ,hd,small⟩ := localize w
  have h : ⟪x,product D direction A Ω w t⟫_ℂ = 0 := by
    apply propagate_product D direction A Ω pos w (innerSL ℂ x) hd _ t
    intro v hv
    obtain ⟨j,hj⟩ := small v hv
    change ⟪x,product D direction A Ω w v⟫_ℂ = 0
    rw [hj, ← inner_conj_symm,hx,map_zero]
  rw [← inner_conj_symm,h,map_zero]

theorem reeh_schlieder (pos : Spectrum D direction) (global : Generates D direction A Ω)
    (localize : Fits D direction A Ω localOps) :
    (Submodule.span ℂ (Set.range fun j => localOps j Ω)).topologicalClosure = ⊤ := by
  apply full (cyclic D direction A Ω localOps pos global localize)
    (Submodule.isClosed_topologicalClosure _)
  exact fun j => Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self j))

/-- In a bounded region, apply this with localOps in the spacelike
complement. Only cyclicity of that complement and locality are used. -/
theorem separating (total : Total (fun j => localOps j Ω)) (L : H →L[ℂ] H)
    (locality : ∀ j, L.comp (localOps j) = (localOps j).comp L) (kill : L Ω = 0) : L = 0 := by
  have h : LinearMap.ker L.toLinearMap = ⊤ := by
    apply full total L.isClosed_ker
    intro j
    change L.comp (localOps j) Ω = 0
    rw [locality,ContinuousLinearMap.comp_apply,kill,map_zero]
  exact LinearMap.ker_eq_top.mp h |> fun e => ContinuousLinearMap.ext (LinearMap.congr_fun e)

theorem local_separation (pos : Spectrum D direction) (global : Generates D direction A Ω)
    (localize : Fits D direction A Ω localOps) (L : H →L[ℂ] H)
    (locality : ∀ j, L.comp (localOps j) = (localOps j).comp L) (kill : L Ω = 0) : L = 0 :=
  separating Ω localOps (cyclic D direction A Ω localOps pos global localize) L locality kill

end
end FromAxioms.LocalVacuumCyclicity
