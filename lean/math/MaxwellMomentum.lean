import math.MaxwellBalance
import math.MaxwellCalculus

/-!
# Local momentum transfer and Maxwell stress

In the chosen units the momentum density is the Poynting vector.
The spatial momentum current is the negative of the engineering
Maxwell stress. Its outward flux and the force on the charges account
for the change in the field momentum in any rectangular box.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded Poynting MaxwellPotential MeasureTheory
open scoped ContDiff

def force (E B j : Field) (ρ : Scalar) (i : Fin 3) (x : Event) :=
  ρ x * E i x + flow 1 j B i x

def stress (E B : Field) (i k : Fin 3) : Scalar :=
  (if k = i then energy 1 1 E B else 0) - E i * E k - B i * B k

variable {E B j : Field} {ρ : Scalar}

theorem stress_symm (E B : Field) (i k : Fin 3) : stress E B i k = stress E B k i := by
  simp only [stress,eq_comm (a := k) (b := i),mul_comm]

theorem stress_regular (h : MaxwellLaws E B j ρ) (i : Fin 3) :
    Regular (stress E B i) := by
  intro k
  unfold stress
  apply ContDiff.sub _ ((h.b _).mul (h.b _))
  apply ContDiff.sub _ ((h.e _).mul (h.e _))
  split
  · exact energy_smooth h.toEquations
  · exact contDiff_const

theorem directional_energy (h : MaxwellLaws E B j ρ) (u x : Event) :
    dir u (energy 1 1 E B) x =
      ∑ k, (dir u (E k) x * E k x + dir u (B k) x * B k x) := by
  let U := fun i y => (1:ℝ)/2 * (E i y)^2 + (1:ℝ)⁻¹/2 * (B i y)^2
  have de i := ((h.e i).differentiable (by simp) x).hasFDerivAt
  have db i := ((h.b i).differentiable (by simp) x).hasFDerivAt
  have du (i) : HasFDerivAt (U i) _ x :=
    (((de i).pow 2).const_mul _).add (((db i).pow 2).const_mul _)
  have d := HasFDerivAt.sum (u := Finset.univ) (fun i _ => du i)
  rw [show (∑ i, U i) = energy 1 1 E B from by ext y; simp [energy,U]] at d
  rw [dir,d.fderiv,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dir,smul_apply,add_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,
    Nat.reduceSub,pow_one]
  ring

theorem stress_div (h : MaxwellLaws E B j ρ) (i : Fin 3) (x : Event) :
    div (stress E B i) x = flow 1 E (rot E) i x + flow 1 B (rot B) i x -
      ρ x * E i x := by
  let U : Field := fun k => if k = i then energy 1 1 E B else 0
  let D : Field → Field := fun V k => V i * V k
  have hu : Regular U := by
    intro k
    unfold U
    split
    · exact energy_smooth h.toEquations
    · exact contDiff_const
  have hd {V : Field} (hv : Regular V) : Regular (D V) := fun k => (hv i).mul (hv k)
  have e : div U = dir (axis i) (energy 1 1 E B) := by
    rw [div,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [U]
    · intro k _ hk
      simp [U,hk,dir_null]
  have pair {V : Field} (hv : Regular V) :
      (∑ k, dir (axis i) (V k) x * V k x) - div (D V) x =
        flow 1 V (rot V) i x - div V x * V i x := by
    rw [div_at,div_at]
    simp only [D,dir_product (hv _) (hv _)]
    have hl (v : Fin 3 → ℝ) : (∑ k, v k) = v i + v (i+1) + v (i+2) := by
      simpa [Finset.sum_apply] using congrFun (cycle (fun k _ => v k) i) x
    rw [hl,hl,hl]
    have h1 : i+1+1 = i+2 := by fin_cases i <;> rfl
    have h2 : i+1+2 = i := by fin_cases i <;> rfl
    have h3 : i+2+1 = i := by fin_cases i <;> rfl
    have h4 : i+2+2 = i+1 := by fin_cases i <;> rfl
    simp only [flow,rot,h1,h2,h3,h4]
    ring
  change div (U - D E - D B) x = _
  rw [div_sub (hu.sub (hd h.e)) (hd h.b),div_sub hu (hd h.e),e,Pi.sub_apply,
    Pi.sub_apply,directional_energy h,Finset.sum_add_distrib]
  have ha := pair (V := E) h.e
  have hb := pair (V := B) h.b
  rw [h.electric_flux] at ha
  rw [h.magnetic_flux,Pi.zero_apply,zero_mul,sub_zero] at hb
  linarith

theorem momentum_rate (h : MaxwellLaws E B j ρ) (i : Fin 3) (x : Event) :
    dir T (flow 1 E B i) x =
      -flow 1 E (rot E) i x - flow 1 B (rot B) i x - flow 1 j B i x := by
  have he k := ((h.e k).differentiable (by simp) x).hasFDerivAt
  have hb k := ((h.b k).differentiable (by simp) x).hasFDerivAt
  have d : HasFDerivAt (flow 1 E B i) _ x :=
    (((he (i+1)).mul (hb (i+2))).sub ((he (i+2)).mul (hb (i+1)))).const_mul _
  rw [dir,d.fderiv]
  have step (k) : dir T (E k) x = rot B k x - j k x := by simpa using h.ampere x k
  have g := h.faraday x
  unfold dir at step g
  simp only [flow,smul_apply,smul_eq_mul,sub_apply,add_apply,step,g]
  ring

theorem momentum (h : MaxwellLaws E B j ρ) (i : Fin 3) :
    dir T (flow 1 E B i) = -force E B j ρ i - div (stress E B i) := by
  funext x
  rw [momentum_rate h,Pi.sub_apply,Pi.neg_apply,stress_div h,force]
  ring

theorem region_momentum (h : MaxwellLaws E B j ρ) (hρ : Continuous ρ)
    (R : Region) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in R.V, flow 1 E B i (s,y))
      (-(∫ y in R.V, force E B j ρ i (t,y)) - R.outward (atTime (stress E B i) t)) t := by
  have hf : Continuous (force E B j ρ i) := by
    have he (i) := (h.e i).continuous
    have hb (i) := (h.b i).continuous
    have hj := h.j
    exact (hρ.mul (he _)).add (continuous_const.mul
      (((hj (i+1)).mul (hb (i+2))).sub ((hj (i+2)).mul (hb (i+1)))))
  have integrable {v : Scalar} (hv : Continuous v) :
      IntegrableOn (fun y => v (t,y)) R.V volume :=
    (hv.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact R.compact
  have d := Poynting.rate (flow_smooth h.toEquations i) R t
  rw [momentum h] at d
  simp only [Pi.sub_apply,Pi.neg_apply] at d
  have hn : IntegrableOn (fun y => -force E B j ρ i (t,y)) R.V volume :=
    (integrable hf).neg
  rw [integral_sub hn (integrable (stress_regular h i).div.continuous),
    integral_neg,volume_div (stress_regular h i)] at d
  exact d

end
end Theory.Electrodynamics
