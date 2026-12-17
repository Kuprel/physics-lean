import FromAxioms.WeylVacuum

/-!
# Positive null translations of scalar wedge packets

Write u = x¹ + x⁰. Translating a test by b ≥ 0 in u stays in the wedge.
In the momentum integral this multiplies the packet by exp(i p₊ b).
Continue b through the upper half plane using b = exp(i π z). This
interpolates between translating the second and the first Weyl vector.
-/

namespace FromAxioms.NullWedge
noncomputable section
open WedgeWave WedgeTest WedgeBoost WedgeCorrelation WeylVacuum ModularStrip
  MeasureTheory Complex
open scoped NNReal Real ComplexConjugate

def offset (b : ℝ) : X := ((b,0),0)

def advance (b : ℝ≥0) (f : Test) : Test := by
  refine ⟨fun x => f.val (x - offset b), (smooth f).comp (by fun_prop), ?_, ?_⟩
  · exact (compact f).comp_isClosedEmbedding (Homeomorph.subRight (offset b)).isClosedEmbedding
  intro x hx
  have h : x - offset b ∈ wedge := localize f
    (tsupport_comp_subset_preimage f.val (continuous_id.sub continuous_const) hx)
  simp only [wedge,Set.mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,offset,sub_zero] at h
  exact ⟨lt_of_le_of_lt b.property (sub_pos.mp h.1),h.2⟩

theorem advance_apply (b : ℝ≥0) (f : Test) (x : X) :
    (advance b f).val x = f.val (x - offset b) := rfl

@[simp] theorem zero (f : Test) : advance 0 f = f := by
  apply Subtype.ext
  funext x
  simp only [advance_apply,NNReal.coe_zero,show offset 0 = 0 from rfl,sub_zero]

theorem add (b c : ℝ≥0) (f : Test) : advance (b+c) f = advance b (advance c f) := by
  apply Subtype.ext
  funext x
  simp only [advance_apply,sub_sub,NNReal.coe_add]
  rw [show offset ((b:ℝ)+c) = offset b + offset c by simp [offset]]

theorem dilate (b c : ℝ≥0) (s : ℝ) (h : (c:ℝ) = Real.exp (-s)*b) (f : Test) :
    advance b (act s f) = act s (advance c f) := by
  apply Subtype.ext
  funext x
  rw [advance_apply,apply_act,apply_act,advance_apply]
  simp [boost,offset,h,mul_sub]

def character (p : X) (z : ℂ) := exp (I * p.1.1 * z)

theorem translate (b : ℝ≥0) (f : Test) (p : X) :
    packet (advance b f) p 0 = character p b * packet f p 0 := by
  let : (volume : Measure X).IsAddLeftInvariant := by
    let v := (volume : Measure ℝ).prod (volume : Measure ℝ)
    exact Measure.prod.instIsAddLeftInvariant (μ:=v) (ν:=v)
  rw [packet,packet,← integral_add_left_eq_self _ (offset b),← integral_const_mul]
  congr 1
  funext x
  rw [add_comm (offset b) x,advance_apply,add_sub_cancel_right,real_smul,real_smul,mul_left_comm (character p b)]
  congr 1
  rw [wave,wave,character,← exp_add]
  simp only [offset,phase,Prod.fst_add,Prod.snd_add,add_zero,ofReal_add,
    show twist 0 = 1 by simp [twist]]
  congr 1
  ring

theorem conjugate (p : X) (r : ℝ) : conj (character p r) = character p (-r) := by
  simp only [character,← exp_conj,map_mul,conj_I,conj_ofReal,neg_mul,mul_neg]

theorem together {S : Spectrum} (b : ℝ≥0) (f g : Test) :
    cov S (advance b f) (advance b g) = cov S f g := by
  unfold cov
  congr 1
  funext p
  rw [translate,translate,map_mul,conjugate]
  have k : character p (-(b:ℂ)) * character p b = 1 := by
    rw [character,character,← exp_add,mul_neg,neg_add_cancel,exp_zero]
  calc
    _ = (character p (-(b:ℂ)) * character p b) *
        (conj (packet f p 0) * packet g p 0) := by ring
    _ = _ := by rw [k,one_mul]

def radius (t : ℝ) : ℝ≥0 := ⟨Real.exp (-π*t), (Real.exp_pos _).le⟩

variable (S : Spectrum) (f g : Test)

def continued (z : ℂ) :=
  ∫ p, (conj (packet f p 0) * packet g p 0) * character p (twist z) ∂S.μ

theorem regular_translation : Regular (continued S f g) := by
  have hc (a : Test) : Continuous (fun p : X × ℂ => packet a p.1 0) := by
    have h : Continuous (fun p : X × ℂ => (p.1,(0:ℂ))) := by fun_prop
    simpa only [Function.comp_def,Function.uncurry] using (packet_cont a).comp h
  have ht : Continuous (fun p : X × ℂ => character p.1 (twist p.2)) := by
    unfold character twist
    fun_prop
  refine StripIntegral.regular
    (F:=fun p z => (conj (packet f p 0) * packet g p 0) * character p (twist z))
    ?_ ?_ (finite_pair S f g).norm ?_
  · simpa only [Function.uncurry,Function.comp_def,Pi.mul_def] using!
      ((continuous_conj.comp (hc f)).mul (hc g)).mul ht
  · apply ae_of_all
    intro p
    apply Differentiable.differentiableOn
    unfold character twist
    fun_prop
  filter_upwards [S.forward] with p hp z hz
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [character,norm_exp,Real.exp_le_one_iff]
  simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,
    mul_zero,sub_zero,zero_add,zero_sub]
  exact neg_nonpos.mpr (mul_nonneg hp.1 (twist_pos hz))

theorem boundary : Boundary
    (fun t => overlap S f (advance (radius t) g))
    (fun t => overlap S (advance (radius t) f) g) := by
  refine ⟨_,exp_shift (regular_translation S f g) (-(cov S f f + cov S g g)/2),
    fun t => ?_,fun t => ?_⟩
  · simp only [overlap,together,continued,twist_edge]
    congr 2
    unfold cov
    congr 1
    funext p
    rw [translate]
    change _ = _ * (character p (Real.exp (-π*t)) * packet g p 0)
    ring
  simp only [overlap,together,continued,twist_turn,twist_edge]
  congr 2
  unfold cov
  congr 1
  funext p
  rw [translate,map_mul,conjugate]
  change _ = character p (-(Real.exp (-π*t):ℂ)) * _ * _
  ring

end
end FromAxioms.NullWedge
