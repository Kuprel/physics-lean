import FromAxioms.LightFrontPacket
import FromAxioms.ModularGraph
import FromAxioms.StripIntegral

/-!
# Weak analytic continuation of mass-shell vectors

Integrability in the open strip is unnecessary. Test the bounded
pointwise continuations against integrable vectors and use uniform
convergence on both edges to pass to all square-integrable vectors.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open scoped SchwartzMap

private theorem edge_limit {u : ℝ → One} {b : ℝ} (hu : ∀ t, ‖u t‖ ≤ b)
    {g : ℕ → One} {x : One} (h : Tendsto g atTop (𝓝 x)) :
    TendstoUniformly (fun n t => ⟪g n,u t⟫_ℂ) (fun t => ⟪x,u t⟫_ℂ) atTop := by
  refine ModularGraph.uniform (b := fun n => ‖x - g n‖ * b)
    (by simpa using (ModularGraph.norm_diff h).mul_const b) (fun n t => ?_)
  rw [← inner_sub_left]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _))

theorem weak {u v : ℝ → One} {b c : ℝ}
    (hu : ∀ t, ‖u t‖ ≤ b) (hv : ∀ t, ‖v t‖ ≤ c)
    (F : Parameters → ℂ → ℂ) (hc : Continuous (Function.uncurry F))
    (hd : ∀ p, DifferentiableOn ℂ (F p) inside)
    (B : ℝ) (hb : ∀ p z, z ∈ strip → ‖F p z‖ ≤ B)
    (l : ∀ t, ⇑(u t) =ᵐ[volume] fun p => F p (edge t))
    (r : ∀ t, ⇑(v t) =ᵐ[volume] fun p => F p (1 + edge t)) (x : One) :
    Boundary (fun t => ⟪x,u t⟫_ℂ) (fun t => ⟪x,v t⟫_ℂ) := by
  let : Measure.IsAddHaarMeasure (volume : Measure Parameters) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Plane)
  obtain ⟨a,ha,k⟩ := mem_closure_iff_seq_limit.mp
    (SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  refine Boundary.limit (u := fun n t => ⟪a n,u t⟫_ℂ) (v := fun n t => ⟪a n,v t⟫_ℂ)
    (fun n => ?_) (edge_limit hu k) (edge_limit hv k)
  obtain ⟨g,hg⟩ := ha n
  have gi : Integrable (fun p => ‖g p‖ * B) :=
    (memLp_one_iff_integrable.mp (g.memLp 1 volume)).norm.mul_const B
  let G := fun p z => conj (g p) * F p z
  have reg : Regular (fun z => ∫ p, G p z) := by
    refine StripIntegral.regular (F:=G) ?_ (ae_of_all _ fun p =>
      (hd p).const_mul (conj (g p))) gi (ae_of_all _ fun p z hz => ?_)
    · exact (continuous_conj.comp (g.continuous.comp continuous_fst)).mul hc
    unfold G
    rw [norm_mul,norm_conj]
    exact mul_le_mul_of_nonneg_left (hb p z hz) (norm_nonneg _)
  have eq (w : One) (z : ℂ) (e : ⇑w =ᵐ[volume] fun p => F p z) :
      (∫ p, G p z) = ⟪a n,w⟫_ℂ := by
    rw [← hg,SchwartzMap.toLpCLM_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 2 volume,e] with p h i
    simp only [G,RCLike.inner_apply,h,i,mul_comm]
  exact ⟨_,reg,fun t => eq _ _ (l t),fun t => eq _ _ (r t)⟩

theorem shell_cone (m : ℝ) (p : Parameters) : point m p ∈ cone := by
  simp only [cone,Set.mem_ofPred_eq,point]
  constructor <;> positivity

def along (b : ℝ) : One ≃ₗᵢ[ℂ] One :=
  rotate ((momentum_meas.comp measurable_fst).mul_const b)

theorem along_ae (b : ℝ) (x : One) :
    ⇑(along b x) =ᵐ[volume] fun p => unit (momentum p.1 * b) * x p :=
  rotate_ae _ _

theorem along_ket (m b : ℝ) (f : Test) :
    ⇑(along b (ket m f)) =ᵐ[volume]
      fun p => NullWedge.character (point m p) b * amplitude m f p := by
  filter_upwards [along_ae b (ket m f),ket_ae m f] with p h k
  rw [h,k,unit,NullWedge.character,ofReal_mul]
  change exp _ * _ = exp (I * (momentum p.1 : ℂ) * b) * _
  ring_nf

theorem advance (m : ℝ) (b : ℝ≥0) (f : Test) :
    along b (ket m f) = ket m (NullWedge.advance b f) := by
  apply Lp.ext
  filter_upwards [along_ket m b f,ket_ae m (NullWedge.advance b f)] with p h k
  rw [h,k,amplitude,amplitude,NullWedge.translate]

theorem along_strip (m : ℝ) (f : Test) (x : One) :
    Boundary (fun t => ⟪x,along (Real.exp (-π*t)) (ket m f)⟫_ℂ)
      (fun t => ⟪x,along (-Real.exp (-π*t)) (ket m f)⟫_ℂ) := by
  refine weak (b:=‖ket m f‖) (c:=‖ket m f‖) (fun _ => by simp) (fun _ => by simp)
    (fun p z => NullWedge.character (point m p) (twist z) * amplitude m f p)
    ?_ ?_ (size f) ?_ ?_ ?_ x
  · have := LightFrontShell.continuous m
    exact Continuous.mul (by unfold NullWedge.character twist point; fun_prop)
      ((amp_cont m f).comp continuous_fst)
  · intro p
    apply Differentiable.differentiableOn
    unfold NullWedge.character twist
    fun_prop
  · intro p z hz
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (estimate f (shell_cone m p) (show (0:ℂ) ∈ strip by constructor <;> simp))
    rw [NullWedge.character,norm_exp,Real.exp_le_one_iff]
    simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,
      mul_zero,sub_zero,zero_add,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (shell_cone m p).1 (twist_pos hz))
  · intro t
    simpa only [twist_edge] using along_ket m (Real.exp (-π*t)) f
  intro t
  simpa only [twist_turn,twist_edge,ofReal_neg] using along_ket m (-Real.exp (-π*t)) f

end
end FromAxioms.LightFront
