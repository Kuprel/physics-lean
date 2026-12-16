import FromAxioms.SchwartzSlice
import FromAxioms.SchwartzComplete
import FromAxioms.ParameterTube

/-!
# From translated profiles to joint spacetime testing

Normalize a moving family of profiles by a sufficiently high inverse
power of the spatial radius. Homogeneity moves this power onto the
joint test. The time slices can absorb every fixed power. The iterated
filter lets the required power depend on the seminorm neighborhood.
-/
namespace FromAxioms.MixedTesting
open MeasureTheory Filter Topology
open FiniteIdentity (Distribution)
open SchwartzSlice (slice)
open scoped SchwartzMap
noncomputable section

variable {σ ι : Type} [Fintype σ] [Fintype ι]

abbrev Test (σ ι : Type) [Fintype σ] [Fintype ι] := 𝓢((σ → ℝ) × (ι → ℝ),ℂ)

theorem integrable {g : (σ → ℝ) → ℂ} (c : Continuous g)
    (d : ∀ k : ℕ, Tendsto (fun x => (1+‖x‖)^k • g x) (cocompact _) (𝓝 0)) :
    Integrable g := by
  let μ := (volume : Measure (σ → ℝ))
  let k := μ.integrablePower
  have a : ∀ᶠ x in cocompact (σ → ℝ), ‖(1+‖x‖)^k • g x‖ < 1 :=
    (d k).norm.eventually_lt_const (by simp)
  obtain ⟨K,p,q⟩ := mem_cocompact.mp a
  have f : Continuous (fun x => ‖(1+‖x‖)^k • g x‖) := by fun_prop
  obtain ⟨B,b⟩ := p.bddAbove_image f.continuousOn
  have r (x : σ → ℝ) : ‖(1+‖x‖)^k • g x‖ ≤ max B 1 := by
    by_cases h : x ∈ K
    · exact le_max_of_le_left (b ⟨x,h,rfl⟩)
    · exact le_max_of_le_right (le_of_lt (q h))
  refine ((μ.integrable_pow_neg_integrablePower).const_mul (max B 1)).mono'
    c.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖g x‖ ≤ max B 1 * (1+‖x‖)^(-(k:ℝ))
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv]
  apply (le_div_iff₀' (by positivity)).mpr
  simpa only [norm_smul,Real.norm_of_nonneg (show 0 ≤ (1+‖x‖)^k by positivity)] using r x

variable {E : Type} [TopologicalSpace E] [Zero E] [SMul ℝ E]

def Slow (f : (σ → ℝ) → E) :=
  Tendsto (fun q : ℕ × (σ → ℝ) => ((1+‖q.2‖)^q.1)⁻¹ • f q.2)
    (atTop.curry (cocompact _)) (𝓝 0)

structure Family (W : E → Distribution ι) (m : ℕ) : Prop where
  joint : Continuous (fun q : E × FiniteEdge.Test ι => W q.1 q.2)
  scale : ∀ (u : E) (c : ℝ) (p : FiniteEdge.Test ι), 0 < c → W (c • u) p = c^m • W u p

variable {m : ℕ} {W : E → Distribution ι} {f : (σ → ℝ) → E}

def effect (W : E → Distribution ι) (f : (σ → ℝ) → E)
    (p : Test σ ι) (x : σ → ℝ) := W (f x) (slice x p)

omit [Zero E] in
theorem balance (h : Family W m) (p : Test σ ι) (k n : ℕ) (x : σ → ℝ) :
    W (((1+‖x‖)^n)⁻¹ • f x) ((1+‖x‖)^(n*m+k) • slice x p) =
    (1+‖x‖)^k • effect W f p x := by
  rw [h.scale _ _ _ (by positivity),ContinuousLinearMap.map_smul_of_tower,smul_smul,
    inv_pow,← pow_mul,pow_add,inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem rapid (h : Family W m) (b : Slow f) (p : Test σ ι) (k : ℕ) :
    Tendsto (fun x => (1+‖x‖)^k • effect W f p x) (cocompact _) (𝓝 0) := by
  have a : Tendsto (fun q : ℕ × (σ → ℝ) => (1+‖q.2‖)^(q.1*m+k) • slice q.2 p)
      (atTop.curry (cocompact _)) (𝓝 0) :=
    Tendsto.curry (f := fun n x => (1+‖x‖)^(n*m+k) • slice x p)
      (Eventually.of_forall fun n => SchwartzSlice.decay _ _)
  have v := (h.joint.tendsto (0,0)).comp (b.prodMk_nhds a)
  simp only [Function.comp_def,map_zero,balance h] at v
  intro s hs
  exact (eventually_curry_iff.mp (v.eventually hs)).exists.choose_spec

theorem finite (h : Family W m) (c : Continuous f) (b : Slow f) (p : Test σ ι) :
    Integrable (effect W f p) :=
  integrable (h.joint.comp (c.prodMk (SchwartzSlice.continuous p))) (rapid h b p)

theorem distribution (h : Family W m) (c : Continuous f) (b : Slow f) :
    ∃ L : Test σ ι →L[ℂ] ℂ, ∀ p, L p = ∫ x, W (f x) (slice x p) := by
  have : CompleteSpace (Test σ ι) := SchwartzComplete.complete
  have : (uniformity (Test σ ι)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  have l : ParameterTube.Linear (fun p : Test σ ι => ∫ x, effect W f p x) := by
    refine ParameterTube.integrate (G := effect W f) ?_ ?_ (finite h c b)
    · exact fun x => ⟨((W (f x)).comp (slice x)).restrictScalars ℝ,fun _ => rfl⟩
    · exact fun p => h.joint.comp (c.prodMk (SchwartzSlice.continuous p))
  refine ⟨{ toFun := fun p => ∫ x, effect W f p x
            map_add' := ?_
            map_smul' := ?_
            cont := l.continuous },fun _ => rfl⟩
  · intro p q
    simp only [effect,map_add]
    exact integral_add (finite h c b _) (finite h c b _)
  · intro r p
    simp only [effect,map_smul,RingHom.id_apply]
    exact integral_smul _ _

end
end FromAxioms.MixedTesting
