import math.StoneCore
import math.SchrodingerFourier
import math.StoneVonNeumann

/-!
# Position and momentum on Euclidean L²

The parameter `scale` is an arbitrary real number. We identify the **closure of the actual graph** on Schwartz functions
with the graph of a self-adjoint operator. The two converse domain tests
are pointwise multiplication in position space and weak differentiation
against every Schwartz function, respectively.
-/
namespace Theory.CanonicalDomains
open MeasureTheory Complex SchwartzMap FourierTransform LineDeriv Submodule
open SchrodingerMath SchrodingerMath.Fourier
open scoped InnerProductSpace Real
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def symbol (v : X) (x : X) := ⟪x,v⟫_ℝ

def frequency (scale : ℝ) (v : X) (x : X) := 2 * π * scale * symbol v x

theorem symbol_growth (v : X) : (symbol v).HasTemperateGrowth :=
  ((innerSL ℝ).flip v).hasTemperateGrowth

theorem frequency_growth (scale : ℝ) (v : X) : (frequency scale v).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (2 * π * scale)).mul (symbol_growth v)

def position (v : X) : 𝓢(X,ℂ) →L[ℂ] 𝓢(X,ℂ) :=
  smulLeftCLM ℂ (fun x => (symbol v x : ℂ))

def momentum (scale : ℝ) (v : X) : 𝓢(X,ℂ) →L[ℂ] 𝓢(X,ℂ) :=
  (-I * scale) • lineDerivOpCLM ℂ 𝓢(X,ℂ) v

theorem position_apply (v : X) (f : 𝓢(X,ℂ)) (x : X) :
    position v f x = (symbol v x : ℂ) * f x :=
  smulLeftCLM_apply_apply (ofRealCLM.hasTemperateGrowth.comp (symbol_growth v)) f x

theorem momentum_apply (scale : ℝ) (v : X) (f : 𝓢(X,ℂ)) :
    momentum scale v f = (-I * scale) • ∂_{v} f := rfl

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

abbrev wave (f : 𝓢(X,ℂ)) : Space X := f.toLp 2 volume

theorem total : CyclicIsometry.Total (fun f : 𝓢(X,ℂ) => wave f) := by
  intro x hx
  have hd : DenseRange (fun f : 𝓢(X,ℂ) => wave f) := denseRange_toLpCLM ENNReal.ofNat_ne_top
  have eq : (fun y : Space X => ⟪y,x⟫_ℂ) = fun _ => 0 :=
    hd.equalizer (continuous_id.inner continuous_const) continuous_const (funext hx)
  exact inner_self_eq_zero.mp (congrFun eq x)

def testGraph (A : 𝓢(X,ℂ) →L[ℂ] 𝓢(X,ℂ)) :=
  Set.range (fun f : 𝓢(X,ℂ) => (wave f, wave (A f)))

private theorem core_linear {D E : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a b : D →ₗ[ℂ] E) (F : Stone.Flow E) (total_a : CyclicIsometry.Total a)
    (ha : ∀ f, (a f,b f) ∈ (Stone.generator F).graph)
    (hi : ∀ f t, ∃ g, a g = F.U t (a f)) :
    closure (Set.range fun f => (a f,b f)) = ((Stone.generator F).graph : Set _) := by
  have hv (f : D) :
      HasDerivAt (fun t => F.U t (a f)) (-I • b f) 0 := by
    obtain ⟨z,hz,hb⟩ := (LinearPMap.mem_graph_iff _).mp (ha f)
    change z.val = a f at hz
    change Stone.generator F z = b f at hb
    rw [← hz,← hb]
    exact Stone.at_zero F z
  have h := StoneCore.graph_closed_span F a b total_a hv hi
  have he : (Set.range fun f => (a f,b f)) = ((a.prod b).range : Set (E × E)) :=
    (LinearMap.coe_range (a.prod b)).symm
  rw [← h,he,Submodule.span_eq,Submodule.topologicalClosure_coe]

private theorem core (A : 𝓢(X,ℂ) →L[ℂ] 𝓢(X,ℂ)) (F : Stone.Flow (Space X))
    (ha : ∀ f : 𝓢(X,ℂ), (wave f,wave (A f)) ∈ (Stone.generator F).graph)
    (hi : ∀ (f : 𝓢(X,ℂ)) t, ∃ g, wave g = F.U t (wave f)) :
    closure (testGraph A) = ((Stone.generator F).graph : Set _) :=
  let j := (toLpCLM ℂ ℂ 2 (volume : Measure X)).toLinearMap
  core_linear j (j.comp A.toLinearMap) F total ha hi

private theorem adjoint_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →ₗ.[ℂ] E} (ha : IsSelfAdjoint A)
    {D : Type*} (a b : D → E)
    (hc : closure (Set.range fun i => (a i,b i)) = (A.graph : Set _)) (u v : E) :
    (u,v) ∈ A.graph ↔ ∀ i, ⟪b i,u⟫_ℂ = ⟪a i,v⟫_ℂ := by
  have eq : A.graph = A.graph.adjoint := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint ha.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp ha]
  rw [eq,Submodule.mem_adjoint_iff]
  constructor
  · intro h i
    exact sub_eq_zero.mp (h _ _ (show (a i,b i) ∈ (A.graph : Set _) by
      rw [← hc]
      exact subset_closure ⟨i,rfl⟩))
  · intro h x y hxy
    have sub : (A.graph : Set _) ⊆ {w : E × E | ⟪w.2,u⟫_ℂ = ⟪w.1,v⟫_ℂ} := by
      rw [← hc]
      apply closure_minimal _ (isClosed_eq (continuous_snd.inner continuous_const)
        (continuous_fst.inner continuous_const))
      rintro _ ⟨i,rfl⟩
      exact h i
    exact sub_eq_zero.mpr (sub hxy)

def phaseGroup (v : X) : Stone.Flow (Space X) :=
  Multiplier.flow (LinearIsometryEquiv.refl ℂ (Space X))
    (symbol_growth v).1.continuous.measurable

def shiftGroup (scale : ℝ) (v : X) : Stone.Flow (Space X) :=
  evolution (frequency_growth scale v)

def Q (v : X) := Stone.generator (phaseGroup v)
def P (scale : ℝ) (v : X) := Stone.generator (shiftGroup scale v)

theorem position_maximal (v : X) (f g : Space X) :
    (f,g) ∈ (Q v).graph ↔ ⇑g =ᵐ[volume] fun x => (symbol v x : ℂ) * f x :=
  Multiplier.graph (LinearIsometryEquiv.refl ℂ (Space X))
    (symbol_growth v).1.continuous.measurable _ _

theorem position_domain (v : X) (f : Space X) :
    f ∈ (Q v).domain ↔ MemLp (fun x => (symbol v x : ℂ) * f x) 2 volume :=
  Multiplier.domain (LinearIsometryEquiv.refl ℂ (Space X))
    (symbol_growth v).1.continuous.measurable _

theorem phase_shifts (v : X) (t : ℝ) (u : Space X) :
    ⇑((phaseGroup v).U t u) =ᵐ[volume] fun x => exp (↑(-(t * symbol v x)) * I) * u x :=
  Multiplier.formula (LinearIsometryEquiv.refl ℂ (Space X))
    (symbol_growth v).1.continuous.measurable t u

theorem position_test (v : X) (f : 𝓢(X,ℂ)) : (wave f,wave (position v f)) ∈ (Q v).graph := by
  apply (position_maximal _ _ _).mpr
  filter_upwards [(position v f).coeFn_toLp two_ne_zero volume,f.coeFn_toLp two_ne_zero volume] with x h k
  rw [h,k,position_apply]

theorem position_closure (v : X) :
    closure (testGraph (position v)) = ((Q v).graph : Set _) ∧ IsSelfAdjoint (Q v) := by
  refine ⟨core _ (phaseGroup v) (position_test v) ?_, Stone.self_adjoint _⟩
  intro f t
  let g := smulLeftCLM ℂ (fun x => Multiplier.phase (symbol v x) t) f
  refine ⟨g,Lp.ext ?_⟩
  filter_upwards [g.coeFn_toLp two_ne_zero volume,f.coeFn_toLp two_ne_zero volume,
    phase_shifts v t (wave f)] with x h k a
  rw [h,a,k]
  exact smulLeftCLM_apply_apply (multiplier_temperate (symbol_growth v) t) f x

theorem position_weak (v : X) (f g : Space X) :
    (f,g) ∈ (Q v).graph ↔ ∀ u : 𝓢(X,ℂ),
      ⟪wave (position v u),f⟫_ℂ = ⟪wave u,g⟫_ℂ :=
  adjoint_test (position_closure v).2 wave _ (position_closure v).1 f g

theorem momentum_symbol (scale : ℝ) (v : X) (f : 𝓢(X,ℂ)) (x : X) :
    𝓕 (momentum scale v f) x = (frequency scale v x : ℂ) * 𝓕 f x := by
  rw [momentum_apply,fourier_smul,fourier_lineDerivOp_eq]
  have h : (inner ℝ · v).HasTemperateGrowth := symbol_growth v
  simp only [smul_apply,smulLeftCLM_apply_apply h,smul_eq_mul,
    real_smul,frequency,symbol,ofReal_mul,ofReal_ofNat]
  linear_combination -2 * (π : ℂ) * scale * ⟪x,v⟫_ℝ * 𝓕 f x * I_sq

theorem momentum_test (scale : ℝ) (v : X) (f : 𝓢(X,ℂ)) :
    (wave f,wave (momentum scale v f)) ∈ (P scale v).graph :=
  on_schwartz (frequency_growth scale v) _ _ (momentum_symbol scale v f)

theorem momentum_closure (scale : ℝ) (v : X) :
    closure (testGraph (momentum scale v)) = ((P scale v).graph : Set _) ∧
    IsSelfAdjoint (P scale v) :=
  ⟨core _ (shiftGroup scale v) (momentum_test scale v)
    (fun f t => ⟨_,invariant (frequency_growth scale v) f t⟩),Stone.self_adjoint _⟩

theorem momentum_weak (scale : ℝ) (v : X) (f g : Space X) :
    (f,g) ∈ (P scale v).graph ↔ ∀ u : 𝓢(X,ℂ),
      ⟪wave (momentum scale v u),f⟫_ℂ = ⟪wave u,g⟫_ℂ :=
  adjoint_test (momentum_closure scale v).2 wave _ (momentum_closure scale v).1 f g

theorem wave_smul (c : ℂ) (f : 𝓢(X,ℂ)) : wave (c • f) = c • wave f :=
  (toLpCLM ℂ ℂ 2 (volume : Measure X)).map_smul c f

/-- The weak directional derivative, stated without using the momentum operator. -/
def WeakDerivative (v : X) (f d : Space X) :=
  ∀ u : 𝓢(X,ℂ), ⟪wave (∂_{v} u),f⟫_ℂ = -⟪wave u,d⟫_ℂ

theorem derivative_graph {scale : ℝ} (hnz : scale ≠ 0) (v : X) (f d : Space X) :
    (f,(-I * scale) • d) ∈ (P scale v).graph ↔ WeakDerivative v f d := by
  rw [momentum_weak,WeakDerivative]
  apply forall_congr'
  intro u
  rw [momentum_apply,wave_smul,inner_smul_left,inner_smul_right,map_mul,map_neg,conj_I,
    neg_neg,conj_ofReal,neg_mul,neg_mul,← mul_neg]
  exact mul_right_inj' (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hnz))

theorem momentum_domain {scale : ℝ} (hnz : scale ≠ 0) (v : X) (f : Space X) :
    f ∈ (P scale v).domain ↔ ∃ d, WeakDerivative v f d := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨(-I * scale)⁻¹ • g,(derivative_graph hnz _ _ _).mp ?_⟩
    rwa [smul_inv_smul₀ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hnz))]
  · rintro ⟨d,hd⟩
    exact ⟨_,(derivative_graph hnz _ _ _).mpr hd⟩

theorem momentum_spectrum (scale : ℝ) (v : X) (f g : Space X) :
    (f,g) ∈ (P scale v).graph ↔
      ⇑(𝓕 g : Space X) =ᵐ[volume] fun ξ => (frequency scale v ξ : ℂ) * 𝓕 f ξ :=
  Multiplier.graph (Lp.fourierTransformₗᵢ X ℂ)
    (frequency_growth scale v).1.continuous.measurable _ _

theorem fourier_shift (f : 𝓢(X,ℂ)) (a ξ : X) :
    𝓕 (compSubConstCLM ℂ a f) ξ =
      exp (↑(-2*π*⟪a,ξ⟫_ℝ) * I) * 𝓕 f ξ := by
  rw [fourier_coe,fourier_coe,Real.fourier_eq',Real.fourier_eq',← integral_const_mul,
    ← integral_add_right_eq_self
      (fun x => exp (↑(-2*π*⟪x,ξ⟫_ℝ)*I) • compSubConstCLM ℂ a f x) a]
  apply integral_congr_ae
  filter_upwards with x
  simp only [compSubConstCLM_apply,add_sub_cancel_right,inner_add_left,mul_add,
    ofReal_add,add_mul,exp_add,smul_eq_mul]
  ring

theorem shift_test (scale : ℝ) (v : X) (t : ℝ) (f : 𝓢(X,ℂ)) :
    (shiftGroup scale v).U t (wave f) = wave (compSubConstCLM ℂ ((t*scale) • v) f) := by
  change (evolution (frequency_growth scale v)).U t (wave f) = _
  rw [← Fourier.invariant]
  apply congrArg wave
  apply (fourierEquiv ℂ 𝓢(X,ℂ)).injective
  ext ξ
  change 𝓕 (packet (frequency scale v) f t) ξ = 𝓕 (compSubConstCLM ℂ ((t*scale) • v) f) ξ
  rw [packet_spectrum (frequency_growth scale v),fourier_shift,Multiplier.phase,frequency,
    symbol,real_inner_smul_left,real_inner_comm v ξ]
  congr 4
  ring

/-- The generator convention is U(t) = exp(-itP). -/
theorem translations (scale : ℝ) (v : X) (t : ℝ) (u : Space X) :
    ⇑((shiftGroup scale v).U t u) =ᵐ[volume] fun x => u (x - (t*scale) • v) := by
  let a := (t*scale) • v
  have e : ⇑((shiftGroup scale v).U t) = Weyl.Model.translate a := by
    have hd : DenseRange (fun f : 𝓢(X,ℂ) => wave f) := denseRange_toLpCLM ENNReal.ofNat_ne_top
    apply hd.equalizer ((shiftGroup scale v).U t).continuous
      (Lp.isometry_compMeasurePreserving (measurePreserving_sub_right volume a)).continuous
    funext f
    change (shiftGroup scale v).U t (wave f) = Weyl.Model.translate a (wave f)
    rw [shift_test]
    apply Lp.ext
    filter_upwards [Weyl.Model.translate_ae a (wave f),
      Weyl.Model.shifted a (f.coeFn_toLp two_ne_zero volume),
      (compSubConstCLM ℂ a f).coeFn_toLp two_ne_zero volume] with x ha hb hc
    exact hc.trans (hb.symm.trans ha.symm)
  rw [e]
  exact Weyl.Model.translate_ae a u

/-- The translation distance is independent of the choice of nonzero
scale when the time parameter is divided by the same scale. -/
theorem displacement {scale : ℝ} (hs : scale ≠ 0) (a : ℝ) (v : X) (u : Space X) :
    ⇑((shiftGroup scale v).U (a / scale) u) =ᵐ[volume] fun x => u (x - a • v) := by
  simpa only [div_mul_cancel₀ _ hs] using translations scale v (a / scale) u

end
end Theory.CanonicalDomains
