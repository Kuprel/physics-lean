import FromAxioms.LightFrontBoundary
import FromAxioms.CyclicIsometry

/-!
# Totality of real wedge data after complexification

The null ray of translations suffices. Vanishing on that ray passes
to the opposite ray by the uniqueness of bounded strip extensions.
Transverse translations act in both directions already.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

theorem orthogonal_along (m : ℝ) (x : One)
    (h : ∀ f, ⟪x,ket m f⟫_ℂ = 0) (f : Test) (b : ℝ) :
    ⟪x,along b (ket m f)⟫_ℂ = 0 := by
  have pos (r : ℝ) (hr : 0 ≤ r) : ⟪x,along r (ket m f)⟫_ℂ = 0 := by
    rw [show along r (ket m f) = _ from advance m ⟨r,hr⟩ f,h]
  rcases le_or_gt 0 b with hb|hb
  · exact pos b hb
  obtain ⟨F,k,l,r⟩ := along_strip m f x
  obtain ⟨G,e,g,j⟩ := Boundary.const (0:ℂ)
  have a := k.unique e (fun t => by
    rw [l,g]
    exact pos _ (Real.exp_pos _).le)
  let t := Real.log (-b) / (-π)
  have ht : -Real.exp (-π*t) = b := by
    rw [show -π*t = Real.log (-b) by unfold t; field_simp [Real.pi_ne_zero],
      Real.exp_log (neg_pos.mpr hb),neg_neg]
  simpa only [r,j,ht] using a (right_mem t)

def side (y : Plane) : X := (0,-y)

def move (y : Plane) (f : Test) : Test := by
  refine ⟨fun x => f.val (x - side y), (smooth f).comp (by fun_prop), ?_, ?_⟩
  · exact (compact f).comp_isClosedEmbedding (Homeomorph.subRight (side y)).isClosedEmbedding
  intro x hx
  have h : x - side y ∈ wedge := localize f
    (tsupport_comp_subset_preimage f.val (continuous_id.sub continuous_const) hx)
  simpa only [wedge,Set.mem_ofPred_eq,Prod.fst_sub,side,sub_zero] using h

def dot (y k : Plane) := y.1*k.1 + y.2*k.2

theorem packet_move (y : Plane) (f : Test) (p : X) :
    packet (move y f) p 0 = unit (dot y p.2) * packet f p 0 := by
  let : (volume : Measure X).IsAddLeftInvariant := by
    let v := (volume : Measure Plane)
    exact Measure.prod.instIsAddLeftInvariant (μ:=v) (ν:=v)
  rw [packet,packet,← integral_add_left_eq_self _ (side y),← integral_const_mul]
  congr 1
  funext x
  have s : (move y f).val (side y + x) = f.val x := by
    change f.val (side y + x - side y) = _
    rw [add_sub_cancel_left]
  rw [s,real_smul,real_smul,mul_left_comm (unit _)]
  congr 1
  rw [wave,wave,unit,← exp_add]
  simp only [side,dot,phase,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
    zero_add,ofReal_add,ofReal_neg,ofReal_mul]
  congr 1
  ring

theorem chart_dual (L : StrongDual ℝ Parameters) (p : Parameters) :
    L (chart p) = momentum p.1 * L (1,0) +
      dot (L (0,1,0),L (0,0,1)) p.2 := by
  have h : chart p = momentum p.1 • ((1,0) : Parameters) +
      p.2.1 • ((0,1,0) : Parameters) + p.2.2 • ((0,0,1) : Parameters) := by
    ext <;> simp [chart]
  rw [h,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [dot,smul_eq_mul]
  ring

theorem translate_dual (m : ℝ) (f : Test) (L : StrongDual ℝ Parameters) :
    rotate (L.continuous.measurable.comp embedding.measurable) (ket m f) =
      along (L (1,0)) (ket m (move (L (0,1,0),L (0,0,1)) f)) := by
  apply Lp.ext
  let y := (L (0,1,0),L (0,0,1))
  filter_upwards [rotate_ae (L.continuous.measurable.comp embedding.measurable) (ket m f),
    along_ae (L (1,0)) (ket m (move y f)),ket_ae m f,ket_ae m (move y f)] with p a b c d
  change _ = along _ (ket m (move y f)) p
  rw [a,b,c,d,Function.comp_apply,chart_dual,unit_add,amplitude,amplitude,packet_move,mul_assoc]
  rfl

theorem total (m : ℝ) : CyclicIsometry.Total (ket m) := by
  intro x h
  have e (f : Test) : ⟪x,ket m f⟫_ℂ = 0 := by rw [← inner_conj_symm,h,map_zero]
  apply sees m
  intro f
  have i : ∀ L : StrongDual ℝ Parameters,
      ⟪x,rotate (L.continuous.measurable.comp embedding.measurable) (ket m f)⟫_ℂ = 0 :=
    fun L => by rw [translate_dual,orthogonal_along m x e]
  filter_upwards [separate embedding i,ket_ae m f] with p hp a
  exact hp.imp_right (fun k => a.symm.trans k)

end
end FromAxioms.LightFront
