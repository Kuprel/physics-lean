import math.ImaginaryAverages
import physics.StripTwice

/-!
# Determining real times from imaginary time

The midpoint is a vector by the three-lines bound. Two averages of
a real-time coefficient evaluate to a pairing of two such vectors.
Reflection identifies this pairing using only the endpoint data.
-/
namespace Theory.ImaginaryTime
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

open ModularStrip Stone StripIntegral
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Flow H} {x y z u v w : H}

theorem Bridge.average (h : Bridge U x y z) (a : H) (θ : ℝ) :
    sample θ (StripIntegral.matrix U.U (combine θ x y) a) = mass * ⟪a,z⟫_ℂ := by
  obtain ⟨F,r,l,d,m⟩ := h a
  let f := fun t : ℂ => 1/2+t
  have i : MapsTo f middle inside := by
    intro t ht
    change (1/2+t).re ∈ Ioo (0:ℝ) 1
    have p := abs_lt.mp (show |t.re| < 1/2 from ht)
    norm_num
    constructor <;> linarith [p.1,p.2]
  have j : MapsTo f closedMiddle strip := by
    intro t ht
    change (1/2+t).re ∈ Icc (0:ℝ) 1
    have p := abs_le.mp (show |t.re| ≤ 1/2 from ht)
    norm_num
    constructor <;> linarith [p.1,p.2]
  have df : Differentiable ℂ f := by unfold f; fun_prop
  have s : Smooth (F ∘ f) :=
    ⟨r.hol.differentiableOn.comp df.differentiableOn i,r.cont.comp df.continuous.continuousOn j⟩
  obtain ⟨C,hC⟩ := r.bound
  have b := smooth_one (C:=C) s (fun t ht => hC _ (j ht)) θ
  have c : (F ∘ f) 0 = ⟪a,z⟫_ℂ := by simpa [Function.comp,f,edge,U.zero] using m 0
  rw [← c,← b]
  apply congrArg (sample θ)
  funext t
  change _ = (scale θ : ℂ) * F (1/2+(1/2+edge t)) +
    (scale θ : ℂ)⁻¹ * F (1/2+(-(1/2)+edge t))
  rw [show (1/2:ℂ)+(1/2+edge t)=1+edge t by ring,
    show (1/2:ℂ)+(-(1/2)+edge t)=edge t by ring,d,l]
  simp only [StripIntegral.matrix,combine,map_add,map_smul,inner_add_right,inner_smul_right]

theorem Bridge.double (h : Bridge U x y z) (k : Bridge U u v w) (θ φ : ℝ) :
    sample θ (mean φ (StripIntegral.matrix U.U (combine φ x y) (combine θ u v))) =
      mass * (conj mass * ⟪u,y⟫_ℂ) := by
  have e : mean φ (StripIntegral.matrix U.U (combine φ x y) (combine θ u v)) =
      fun s => mass * conj (StripIntegral.matrix U.U (combine θ u v) z (-s)) := by
    funext s
    unfold mean
    have r := h.average (U.U (-s) (combine θ u v)) φ
    rw [StripIntegral.matrix,inner_conj_symm,← r]
    apply congrArg (sample φ)
    funext t
    rw [StripIntegral.matrix,StripIntegral.matrix,U.add,move]
  rw [e,sample_mul,reflect_sample,k.average,map_mul,inner_conj_symm,h.pairing k]

end
end Theory.ImaginaryTime
