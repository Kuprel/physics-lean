import FromAxioms.WedgeCorrelation
import FromAxioms.VacuumAlgebra
import FromAxioms.CyclicIsometry

/-!
# The scalar vacuum on the local Weyl algebra

The free field is specified by the Weyl relations and the Gaussian
vacuum characteristic functional on real smearings. Cyclicity selects
the vacuum representation of the restricted state. The two-operator
overlap, including its phase, follows from the one-operator expectation.
-/

namespace FromAxioms.WeylVacuum
noncomputable section
open WedgeWave WedgeTest WedgeDecay WedgeBoost WedgeCorrelation Complex MeasureTheory
open scoped Real ComplexConjugate InnerProductSpace

variable (S : Spectrum) (f g : Test)

theorem finite_pair : Integrable (fun p => conj (packet f p 0) * packet g p 0) S.μ := by
  obtain ⟨n,hn⟩ := S.tempered
  have h : Continuous (fun p : X => (p,(0:ℂ))) := by fun_prop
  have c := (continuous_product f g).comp h
  change Continuous (fun p => product f g p 0) at c
  have hz : (0:ℂ) ∈ ModularStrip.strip := by simpa [ModularStrip.edge] using ModularStrip.left_mem 0
  have hi := (hn.const_mul (budget f g n)).mono' c.aestronglyMeasurable
    (S.forward.mono fun p hp => majorant f g n hp hz)
  simpa only [product,map_zero] using hi

theorem sum_packet (p : X) : packet (f+g) p 0 = packet f p 0 + packet g p 0 := by
  have c : Continuous (wave p 0) := (show Differentiable ℝ (wave p 0) from
    fun x => (gradient p x 0).differentiableAt).continuous
  simp only [packet,Submodule.coe_add,Pi.add_apply,add_smul]
  exact integral_add (test_integrable f c) (test_integrable g c)

theorem sum_left (a : Test) : cov S (f+g) a = cov S f a + cov S g a := by
  simp only [cov,sum_packet,map_add,add_mul]
  exact integral_add (finite_pair S f a) (finite_pair S g a)

theorem neg_left : cov S (-f) g = -cov S f g := by
  simp [cov,packet,integral_neg]

theorem hermitian : cov S g f = conj (cov S f g) := by
  simp only [cov,← integral_conj,map_mul,starRingEnd_self_apply,mul_comm]

theorem sum_right (a : Test) : cov S a (f+g) = cov S a f + cov S a g := by
  simp only [cov,sum_packet,mul_add]
  exact integral_add (finite_pair S a f) (finite_pair S a g)

def factor := exp (-I * (cov S f g).im)
def characteristic := exp (-(cov S f f)/2)
def overlap := exp (-(cov S f f + cov S g g)/2 + cov S f g)

theorem combine :
    factor S (-f) g * characteristic S (-f + g) = overlap S f g := by
  have e := sub_conj (cov S f g)
  rw [hermitian S f g |>.symm,ofReal_mul,ofReal_ofNat] at e
  have h : cov S g (-f) = -cov S g f := by
    rw [hermitian S (-f) g,neg_left,map_neg,← hermitian S f g]
  rw [factor,characteristic,overlap,← exp_add,sum_left,sum_right,sum_right,
    signs,neg_left,h,neg_im,ofReal_neg]
  congr 1
  linear_combination -e/2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Vacuum (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  Ω : E
  W : Test → E →L[ℂ] E
  unit : W 0 = 1
  adj : ∀ f, star (W f) = W (-f)
  weyl : ∀ f g, W f * W g = factor S f g • W (f+g)
  gaussian : ∀ f, ⟪Ω,W f Ω⟫_ℂ = characteristic S f
  cyclic : CyclicIsometry.Total (fun f => W f Ω)

variable {S} (V : Vacuum S E)

def vector (f : Test) := V.W f V.Ω

theorem family : DoubleCommutant.Family V.W :=
  ⟨⟨0,V.unit⟩,fun i => ⟨-i,V.adj i⟩,fun i j => ⟨_,_,V.weyl i j⟩⟩

def algebra := VacuumAlgebra.algebra (family V)

theorem gram (f g : Test) : ⟪vector V f,vector V g⟫_ℂ = overlap S f g := by
  unfold vector
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    V.adj,← mul_apply_eq_comp,V.weyl,smul_apply,
    inner_smul_right,V.gaussian,combine]

open ModularStrip

theorem exp_shift {F : ℂ → ℂ} (h : Regular F) (c : ℂ) :
    Regular (fun z => exp (c + F z)) := by
  obtain ⟨b,hb⟩ := h.bound
  refine ⟨⟨(h.hol.differentiableOn.const_add c).cexp,
    (continuousOn_const.add h.hol.continuousOn).cexp⟩, Real.exp (‖c‖ + b), fun z hz => ?_⟩
  rw [norm_exp,Real.exp_le_exp]
  exact (re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add le_rfl (hb z hz)))

theorem ordered (S : Spectrum) (f g : Test) :
    Boundary (fun t => overlap S f (act (rapidity t) g))
      (fun t => overlap S (act (rapidity t) (-g)) (-f)) := by
  obtain ⟨F,h,l,r⟩ := WedgeCorrelation.boundary S f g
  refine ⟨_,exp_shift h (-(cov S f f + cov S g g)/2),fun t => ?_,fun t => ?_⟩
  · simp only [overlap,l,invariant]
  simp only [overlap,r,act_neg,signs,invariant,add_comm]

end
end FromAxioms.WeylVacuum
