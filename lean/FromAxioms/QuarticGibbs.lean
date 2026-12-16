import FromAxioms.GaussianVertex
import FromAxioms.StableTilt

/-!
# Non-Gaussianity of the weakly coupled Wick quartic law at finite cutoff

The sites can be a square grid with weight a² per cell. More generally
they can index a positive quadrature applied to a smoothed Gaussian field.
X represents one smeared observation. Its connected fourth moment has a
strictly negative right derivative at zero coupling whenever it correlates
with a site of positive weight. The size of the resulting interval can
depend on the regulator.
-/
namespace FromAxioms.QuarticGibbs
open GaussianVertex StableTilt ProbabilityTheory MeasureTheory Filter Topology Set
noncomputable section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] {μ : Measure E} [IsGaussian μ]

structure Grid (μ : Measure E) (ι : Type) where
  field : ι → StrongDual ℝ E
  w : ι → ℝ
  nonneg : ∀ i, 0 ≤ w i

theorem dual (μ : Measure E) [IsGaussian μ] (X : StrongDual ℝ E) :
    Observable μ X := ⟨X.continuous, IsGaussian.memLp_dual μ X⟩

namespace Grid
variable (G : Grid μ ι) (X : StrongDual ℝ E) (h : Centered μ)

def vertex (i : ι) (x : E) := wick Var[G.field i; μ] (G.field i x)
def action (x : E) := ∑ i, G.w i * G.vertex i x
def overlap := ∑ i, G.w i * cov[X,G.field i; μ] ^ 4
def moment (n : ℕ) := mean μ G.action (fun x => X x^n)
def connected (t : ℝ) := G.moment X 4 t - 3 * (G.moment X 2 t)^2

omit [Fintype ι] in
theorem vertex_obs (i : ι) : Observable μ (G.vertex i) := by
  have a := dual μ (G.field i)
  exact ((a.pow 4).sub ((Observable.const μ _).mul (a.pow 2))).add (Observable.const μ _)

theorem stable : Stable μ G.action := by
  refine ⟨Observable.sum (F := fun i x => G.w i * G.vertex i x)
    (fun i => (Observable.const μ _).mul (G.vertex_obs i)),
    ∑ i, G.w i * (6 * Var[G.field i; μ] ^ 2), ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (G.nonneg i) (by positivity)
  · intro x
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (lower _ _) (G.nonneg i)

theorem normalized {t : ℝ} (ht : 0 ≤ t) : G.moment X 0 t = 1 := by
  simp only [moment,mean,pow_zero]
  exact div_self (G.stable.partition ht).ne'

include h in
theorem centered [SecondCountableTopology E] [CompleteSpace E] (t : ℝ) :
    G.moment X 1 t = 0 := by
  have symm : μ.map (fun x => -x) = μ := by
    apply Measure.ext_of_charFunDual
    ext1 L
    change charFunDual (μ.map ⇑(-ContinuousLinearMap.id ℝ E)) L = _
    rw [charFunDual_map,IsGaussian.charFunDual_eq,IsGaussian.charFunDual_eq,
      integral_complex_ofReal,integral_complex_ofReal,h,h]
    have e : ⇑(L.comp (-ContinuousLinearMap.id ℝ E)) = -⇑L := by ext; simp
    rw [e,variance_neg]
  have he (x : E) : G.action (-x) = G.action x := by
    simp [action,vertex,wick,show ∀ y : ℝ, (-y)^4 = y^4 by intro; ring]
  let F := fun x => X x * Real.exp (-t * G.action x)
  have hf : Continuous F := X.continuous.mul
    ((continuous_const.mul G.stable.cont).rexp)
  have eq := integral_map (μ := μ) (φ := fun x => -x) (by fun_prop)
    (f := F) hf.aestronglyMeasurable
  rw [symm] at eq
  have odd (x : E) : F (-x) = -F x := by simp [F,he]
  simp_rw [odd,integral_neg] at eq
  have hz : (∫ x, F x ∂μ) = 0 := by linarith only [eq]
  simp only [moment,mean,raw,pow_one]
  exact div_eq_zero_iff.mpr (.inl hz)

/-- The response of an observable to one vertex, including the
derivative of the partition function. -/
def response (f : E → ℝ) (i : ι) (t : ℝ) :=
  mean μ G.action f t * mean μ G.action (G.vertex i) t -
    mean μ G.action (fun x => f x * G.vertex i x) t

def localSlope (i : ι) (t : ℝ) :=
  G.response (fun x => X x^4) i t -
    6 * G.moment X 2 t * G.response (fun x => X x^2) i t

def slopeSum (t : ℝ) := ∑ i, G.w i * G.localSlope X i t

theorem derive {f : E → ℝ} (hf : Observable μ f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (mean μ G.action f) (∑ i, G.w i * G.response f i t) (Ici 0) t := by
  have d := G.stable.response hf ht
  have e (x : E) : f x * G.action x = ∑ i, G.w i * (f x * G.vertex i x) := by
    rw [action,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have a : mean μ G.action G.action t = ∑ i, G.w i * mean μ G.action (G.vertex i) t :=
    StableTilt.linear G.stable ht G.w G.vertex_obs
  rw [a,show (fun x => f x * G.action x) = _ from funext e,
    StableTilt.linear G.stable ht G.w (fun i => hf.mul (G.vertex_obs i)),
    Finset.mul_sum,← Finset.sum_sub_distrib] at d
  convert d using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold response
  ring

theorem derivative {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (G.connected X) (G.slopeSum X t) (Ici 0) t := by
  have a := G.derive ((dual μ X).pow 4) ht
  have b := G.derive ((dual μ X).pow 2) ht
  have d := a.fun_sub ((b.fun_pow 2).const_mul 3)
  convert d using 1 <;> try rfl
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold localSlope moment
  norm_num
  ring

include h in
theorem free : G.connected X 0 = 0 := by
  rw [connected,moment,moment,at_zero,at_zero,(moments h X).1,(moments h X).2.1,sub_self]

include h in
theorem coefficient : G.slopeSum X 0 = -24 * G.overlap X := by
  rw [slopeSum,overlap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨p,q,r⟩ := insertion h X (G.field i)
  simp only [pow_zero,one_mul] at p
  simp only [localSlope,response,at_zero,vertex,p,q,r]
  ring

include h in
theorem weak (hc : ∃ i, 0 < G.w i ∧ cov[X,G.field i; μ] ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), G.connected X t < 0 := by
  obtain ⟨i,hi,hn⟩ := hc
  have ho : 0 < G.overlap X := Finset.sum_pos'
    (fun j _ => mul_nonneg (G.nonneg j) (by positivity))
    ⟨i,Finset.mem_univ _,mul_pos hi (by positivity)⟩
  have d := G.derivative X (t := 0) le_rfl
  rw [G.coefficient X h,hasDerivWithinAt_iff_tendsto_slope] at d
  have u := d.mono_left (nhdsWithin_mono (0:ℝ)
    (show Ioi 0 ⊆ Ici 0 \ {0} from fun t ht => ⟨(mem_Ioi.mp ht).le,(mem_Ioi.mp ht).ne'⟩))
  filter_upwards [u.eventually (eventually_lt_nhds
    (show -24 * G.overlap X < 0 by linarith)),self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field,G.free X h,sub_zero,sub_zero] at ht
  simpa using (div_lt_iff₀ (mem_Ioi.mp ht')).mp ht

end Grid

end
end FromAxioms.QuarticGibbs
