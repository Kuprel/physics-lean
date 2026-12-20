import math.EuclideanWordTime

/-!
# Transport of exact spectral lines from separated data to real time
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Complex HeatGenerator

namespace Sample
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Sample X E} {v : E} {a : ℝ} (m : M.Cyclic)

theorem energy_line (ha : 0 ≤ a) (h : M.T v = Real.exp (-a) • v) :
    (v,a • v) ∈ (energy m).graph := by
  let z : Band := ⟨Real.exp (-a),(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)⟩
  have k (s : ℝ) (hs : 0 ≤ s) : (heat m).T s v = Real.exp (-a*s) • v := by
    change M.calculus (power s) v = _
    rw [M.eigen (z := z) h,Real.exp_mul]
    simp only [power,z,ContinuousMap.coe_mk,max_eq_left hs]
  have b : HasDerivAt (fun t => Real.exp (-a*t) • v) (-(a • v)) (0:ℝ) := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp).smul_const v)
  have d := (b.hasDerivWithinAt (s := halfLine)).congr (f₁ := fun t => (heat m).T t v)
    (fun s hs => k s hs) (k 0 le_rfl)
  refine (energy m).mem_graph_iff.mpr ⟨⟨_,d.differentiableWithinAt⟩,rfl,?_⟩
  exact (congrArg Neg.neg (d.derivWithin HeatGenerator.unique)).trans (neg_neg _)

omit [CompleteSpace E] in
theorem phase {F : Stone.Flow E} (e : (v,a • v) ∈ (Stone.generator F).graph) (t : ℝ) :
    F.U t v = exp (-(I * (a:ℂ) * t)) • v := by
  obtain ⟨x,hx,hy⟩ := (Stone.generator F).mem_graph_iff.mp e
  change x.val = v at hx
  change Stone.generator F x = a • v at hy
  let k : ℂ := I * (a:ℂ)
  have d (s : ℝ) : HasDerivAt (fun u : ℝ => exp (k * u) • F.U u v) 0 s := by
    have j : HasDerivAt (fun u : ℝ => exp (k * u)) (exp (k * s) * k) s := by
      simpa using (((hasDerivAt_id' s).ofReal_comp.const_mul k).cexp)
    have b : HasDerivAt (fun u : ℝ => F.U u v) ((-k) • F.U s v) s := by
      have r := Stone.schrodinger F x s
      rw [hx,hy,← Complex.coe_smul,map_smul,smul_smul,neg_mul] at r
      exact r
    have D := j.smul b
    rw [smul_smul,mul_neg,neg_smul,neg_add_cancel] at D
    exact D
  have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  simp only [ofReal_zero,mul_zero,exp_zero,one_smul,F.zero] at c
  change F.U t v = exp (-(k * t)) • v
  exact (show exp (-(k * t)) • (exp (k * t) • F.U t v) = F.U t v by
    rw [smul_smul,← exp_add,neg_add_cancel,exp_zero,one_smul]).symm.trans
      (congrArg (fun x => exp (-(k * t)) • x) c)

theorem time_line (ha : 0 ≤ a) (h : M.T v = Real.exp (-a) • v) (t : ℝ) :
    (time m).U t v = exp (-(I * (a:ℂ) * t)) • v := by
  apply phase
  rw [generates]
  exact energy_line m ha h

end Sample

end
end Theory.EuclideanWord
