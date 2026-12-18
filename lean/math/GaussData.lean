import math.MaxwellCauchy

/-!
# Solvability without prescribing initial fields

A line integral constructs electric data of any prescribed divergence.
There is no decay condition, so no total charge restriction is needed.
The magnetic initial data can still include an arbitrary constant field.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded MaxwellPotential Poynting Kirchhoff MeasureTheory Set
open scoped ContDiff

variable {f ρ : Event → ℝ} {j : Field}

def integralLine (l : Event →L[ℝ] ℝ) (u : Event) (f : Scalar) (x : Event) :=
  ∫ t in (0:ℝ)..l x, f (x - l x • u + t • u)

theorem smooth_line (hf : ContDiff ℝ ∞ f) (l : Event →L[ℝ] ℝ) (u : Event) :
    ContDiff ℝ ∞ (integralLine l u f) := by
  let g := fun z : Event × ℝ =>
    f (z.1 - l z.1 • u + (z.2 * l z.1) • u)
  have hg : ContDiff ℝ ∞ g :=
    hf.comp (f := fun z : Event × ℝ => z.1 - l z.1 • u + (z.2 * l z.1) • u) (by fun_prop)
  have h := smooth_integral (μ := volume) (H := g) isOpen_univ
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (fun _ _ _ _ => hg.contDiffAt)
  have he (x) : integralLine l u f x = l x * ∫ t in Icc (0:ℝ) 1, g (x,t) := by
    have a := intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1)
      (fun t : ℝ => f (x - l x • u + t • u)) (l x)
    rw [zero_mul,one_mul,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at a
    exact a.symm
  rw [funext he]
  exact l.contDiff.mul (contDiffOn_univ.mp h)

theorem line_inverse (hf : ContDiff ℝ ∞ f) {l : Event →L[ℝ] ℝ} {u : Event}
    (h : l u = 1) : dir u (integralLine l u f) = f := by
  funext x
  apply (along (smooth_line hf l u) x u).unique
  let g := fun t : ℝ => f (x - l x • u + t • u)
  have hc : Continuous g := hf.continuous.comp (f := fun t : ℝ =>
    x - l x • u + t • u) (by fun_prop)
  have d := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (l x)) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have z (r : ℝ) : integralLine l u f (x + r • u) = ∫ t in (0:ℝ)..(l x + r), g t := by
    simp only [integralLine,map_add,map_smul,h,smul_eq_mul,mul_one,add_smul,g]
    simp only [add_sub_add_right_eq_sub]
  simp_rw [z]
  have ds := ((hasDerivAt_id' (0:ℝ)).const_add (l x))
  rw [show l x = l x + 0 by simp] at d
  simpa only [g,add_zero,sub_add_cancel,mul_one,Function.comp_def] using! d.comp (0:ℝ) ds

def first : Event →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ ℝ Space)

def seed (ρ : Scalar) : Field := ![integralLine first X ρ,0,0]

theorem seed_regular (hr : ContDiff ℝ ∞ ρ) : Regular (seed ρ) := by
  intro i
  fin_cases i
  · exact smooth_line hr first X
  · exact contDiff_const
  · exact contDiff_const

theorem seed_div (hr : ContDiff ℝ ∞ ρ) : div (seed ρ) = ρ := by
  rw [div,Fin.sum_univ_three,x_axis]
  change dir X (integralLine first X ρ) + dir (axis 1) 0 + dir (axis 2) 0 = _
  rw [dir_null,dir_null,add_zero,add_zero,line_inverse hr (show first X = 1 from rfl)]

theorem smooth_atTime {E : Field} (he : Regular E) (s : ℝ) : SmoothData (atTime E s) :=
  fun i => (he i).comp (f := fun y => (s,y)) (contDiff_const.prodMk contDiff_id)

def uniform (v : Space) : Spatial := fun i _ => v i

theorem compatible_seed (s : ℝ) (v : Space) (hr : ContDiff ℝ ∞ ρ)
    (h : dir T ρ + div j = 0) :
    Compatible s (atTime (seed ρ) s) (uniform v) j ρ := by
  refine ⟨h,?_,?_⟩
  · intro y
    rw [← slice_div (seed_regular hr),seed_div hr]
  · intro y
    unfold spatialDiv uniform
    simp

theorem solvable_iff (hj : Regular j) (hr : ContDiff ℝ ∞ ρ) :
    (∃ E B, MaxwellLaws E B j ρ) ↔ dir T ρ + div j = 0 := by
  constructor
  · rintro ⟨E,B,h⟩
    rw [← h.electric_flux,div_rate h.toEquations hj,neg_add_cancel]
  · intro hc
    exact ⟨_,_,evolve_laws (smooth_atTime (seed_regular hr) 0)
      (fun _ => contDiff_const) hj hr (compatible_seed 0 0 hr hc)⟩

theorem nonunique (hj : Regular j) (hr : ContDiff ℝ ∞ ρ) (hc : dir T ρ + div j = 0)
    (s : ℝ) :
    ∃ F : Space → State, Function.Injective F ∧
      ∀ v, MaxwellLaws (F v).1 (F v).2 j ρ ∧ atTime (F v).2 s = uniform v := by
  let F := fun v => evolve s (atTime (seed ρ) s) (uniform v) j ρ
  have p (v) : InitialValue s (atTime (seed ρ) s) (uniform v) j ρ (F v) :=
    evolution (smooth_atTime (seed_regular hr) s)
      (fun _ => contDiff_const) hj hr (compatible_seed s v hr hc)
  refine ⟨F,?_,fun v => ⟨(p v).1,(p v).2.2⟩⟩
  intro v w h
  have he : uniform v = uniform w := by rw [← (p v).2.2,h,(p w).2.2]
  exact funext fun i => congrFun (congrFun he i) 0

end
end Theory.Electrodynamics
