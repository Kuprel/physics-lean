import Mathlib
import YangMills.MaxwellReference

/-!
# Two quadratic Wick insertions in the Wilson reference

The calculation uses the pairing expansion for the actual reference
appearing in a matched construction. It needs no choice of gauge basis.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
noncomputable section
open YangMills

namespace FreeStress
open YM YM.Maxwell YM.Maxwell.Free YM.Maxwell.Wick
open scoped Classical
variable {G : YM.Gauge} {g : GaugeGroup}

variable {x : YM.Points 2}

def singletonMap (G : Gauge) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 => WickPol G) ℂ →ₗ[ℂ] (WickPol G →ₗ[ℂ] ℂ) where
  toFun f := f.toLinearMap 0 0
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def joint (G : Gauge) (x : YM.Points 2) : WickPol G →ₗ[ℂ] WickPol G →ₗ[ℂ] ℂ :=
  (singletonMap G).comp (moment G x).curryLeft

theorem joint_apply (p q : WickPol G) :
    joint G x p q = moment G x ![p,q] := by
  change moment G x (Fin.cons p (Function.update (0 : Fin 1 → WickPol G) 0 q)) = _
  apply congrArg
  funext i
  fin_cases i <;> simp

theorem joint_square (h : x ∈ conf _) (p q : Factor G) :
    joint G x (letter p * letter p) (letter q * letter q) =
      2 * linkEntry (x 0,p) (x 1,q) ^ 2 := by
  let L : Fin 2 → Factor G := ![p,q]
  have e : ![letter p * letter p,letter q * letter q] = bag id L [0,0,1,1] := by
    funext i
    fin_cases i <;> simp [bag,L]
  rw [joint_apply,e,bag_rec _ _ _ h]
  simp only [List.map_cons,List.map_nil,id_eq, pair_step,pulls_cons,pulls_nil,
    link_zero, zero_mul, add_zero, zero_add]
  rw [pairCost]
  simp [L]
  ring

variable (G) (x : YM.Points 2) (a b i j : YM.Axis)

theorem joint_phi (h : x ∈ conf _) :
    joint G x (phi a a i i) (phi b b j j) =
    ↑(G.lieDim : ℕ) * (2 * (↑(bareCurl a i b j (x 0 - x 1)) : ℂ)^2) := by
  have n : x 0 ≠ x 1 := h.ne (by decide)
  let u (c : G.ColorIndex) (m l : YM.Axis) : Factor G := ⟨0,omegaLeg c m l⟩
  unfold phi
  rw [map_sum (joint G x),LinearMap.sum_apply]
  have k (c d : G.ColorIndex) :
      joint G x (symbol 0 (omegaLeg c a i) * symbol 0 (omegaLeg c a i))
        (symbol 0 (omegaLeg d b j) * symbol 0 (omegaLeg d b j)) =
      if c=d then (2 * (↑(bareCurl a i b j (x 0 - x 1)) : ℂ)^2) else 0 := by
    rw [show symbol 0 (omegaLeg c a i) = letter (u c a i) from rfl,
      show symbol 0 (omegaLeg d b j) = letter (u d b j) from rfl,
      joint_square h,link_eq _ _ _ _ n]
    simp only [u,omega_K_eq c d a i b j n]
    split <;> simp
  simp_rw [map_sum,k]
  simp [Gauge.ColorIndex]

variable (k : YM.Axis)

theorem basis_unit : ‖basis k‖ = 1 := by simp [basis]

theorem reflector :
    (house (basis k)).val a b =
    if a=b then (if a=k then -1 else 1) else 0 := by
  simp only [house,houseM,Matrix.of_apply,basis_unit,one_pow,inv_one,mul_one,
    show basis k a = kr a k from rfl,show basis k b = kr b k from rfl,kr_eq]
  split_ifs <;> norm_num <;> grind

theorem curl_square :
    (bareCurl a i b j (basis k))^2 =
    (4*normal)^2 * (if a=i then 0 else
      if a=b then (if j=i then 1 else 0) else (if i=b ∧ j=a then 1 else 0)) := by
  have h : basis k ≠ 0 := norm_ne_zero_iff.mp (by rw [basis_unit]; norm_num)
  rw [bare_formula _ _ _ _ h,basis_unit,one_pow,inv_one,one_pow,mul_one,mul_pow]
  congr 1
  simp only [wedge,reflector]
  by_cases h : a=i
  · subst i
    simp [mul_comm (_ : ℝ)]
  rw [ite_eq_right h]
  by_cases d : a=b
  · subst b
    by_cases e : j=i
    · subst j
      simp only [ite_true,ite_eq_right h,ite_eq_right (Ne.symm h)]
      split_ifs <;> norm_num
    simp [Ne.symm h,Ne.symm e,e]
  rw [ite_eq_right d]
  by_cases e : i=b
  · subst b
    by_cases f : j=a
    · subst j
      simp only [ite_true,ite_eq_right h,ite_eq_right (Ne.symm h),and_self]
      split_ifs <;> norm_num
    simp [f,Ne.symm f,h]
  simp [e,d]

def covarianceFactor (G : Gauge) : ℂ := ↑G.lieDim * (2 * (↑(4*normal) : ℂ)^2)

theorem joint_sheet (h : x ∈ conf _) (e : x 0 - x 1 = basis k) :
    joint G x (sheetEnergy a a) (sheetEnergy b b) =
      covarianceFactor G * (1 + if a=b then 2 else 0) := by
  unfold sheetEnergy
  rw [map_sum (joint G x),LinearMap.sum_apply]
  simp_rw [map_sum,joint_phi G x a b _ _ h,e,← Complex.ofReal_pow,curl_square,
    Complex.ofReal_mul,Complex.ofReal_pow,apply_ite Complex.ofReal,Complex.ofReal_zero,
    Complex.ofReal_one,← mul_assoc]
  rw [covarianceFactor]
  simp_rw [← Finset.mul_sum]
  congr 1
  · ring
  by_cases p : a=b
  · subst b
    have f (i : YM.Axis) : (∑ j : YM.Axis, if a=i then (0:ℂ) else
        if j=i then 1 else 0) = 1 - if a=i then 1 else 0 := by
      by_cases b : a=i <;> simp [b]
    simp only [ite_true,f,Finset.sum_sub_distrib]
    simp [YM.Axis]
    norm_num
  simp only [ite_eq_right p, ite_and]
  have g (i : YM.Axis) : (∑ j : YM.Axis, if a=i then (0:ℂ) else
      if i=b then (if j=a then 1 else 0) else 0) = if i=b then 1 else 0 := by
    by_cases d : i=b
    · subst i
      simp [p]
    simp [d]
  simp [g]

theorem joint_stress (h : x ∈ conf _) (e : x 0 - x 1 = basis k) :
    joint G x (polStress G a a) (polStress G a a) =
      3 * ↑G.lieDim * (↑(4*normal) : ℂ)^2 := by
  unfold polStress
  rw [map_sub (joint G x),LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    map_sum (joint G x),LinearMap.sum_apply]
  simp_rw [map_sub,map_smul,map_sum,joint_sheet G x _ _ k h e,smul_eq_mul,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [kr_eq,YM.Axis,covarianceFactor]
  simp [← Finset.mul_sum,Finset.sum_add_distrib]
  ring

def amplitude (g : GaugeGroup) : ℝ :=
  3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4

theorem color_rank (g : GaugeGroup) :
    g.core.lieDim = Module.finrank ℝ g.lieAlgebra := by
  have h : g.core.lie = g.lieAlgebra := by
    ext m
    exact (g.generates m).symm
  change Module.finrank ℝ g.core.lie = _
  rw [h]
  rfl

/-- With the Wilson normalization the free stress pair at unit distance
is three times the real dimension of the Lie algebra divided by π⁴. -/
theorem reference_pair (g : GaugeGroup) (h : x ∈ conf _) (e : x 0 - x 1 = basis k) :
    (maxwellReference g).moment x (fun _ => ((maxwellReference g).stress a a).val) =
      (amplitude g : ℂ) := by
  let P := polStress g.core a a
  change moment g.core x (fun _ => -P) = _
  have w : (fun _ : Fin 2 => -P) = ![-P,-P] := by
    funext i
    fin_cases i <;> rfl
  rw [w,← joint_apply,map_neg (joint g.core x),LinearMap.neg_apply,map_neg,neg_neg]
  unfold P
  rw [joint_stress _ _ _ k h e, color_rank,amplitude,normal]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end FreeStress

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.FreeStress.joint_square
#print axioms WilsonPublicCheck.FreeStress.joint_stress
#print axioms WilsonPublicCheck.FreeStress.reference_pair
