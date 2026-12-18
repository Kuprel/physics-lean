import math.EinsteinNormalChart

/-!
# Cubic changes of coordinates on the whole space

Every tensor symmetric in its last three slots occurs as the third
derivatives of a diffeomorphism fixing zero, with identity derivative
and zero Hessian. This realizes the entire coordinate freedom that
remains after the metric and its first derivatives are normalized.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Filter Matrix Realization
open Lovelock (V Idx Array4 Cubic)
open scoped ContDiff Topology

namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem cubic_extension (q : E → E) (hs : ContDiff ℝ ∞ q)
    (hq : ∀ (a : ℝ) (x : E), q (a • x) = (a*a*a) • q x) :
    ∃ f g : E → E, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      f =ᶠ[𝓝 0] (fun x => x + q x) := by
  let b : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩
  let h := fun x => b x • q x
  have hd : ContDiff ℝ ∞ h := b.contDiff.smul hs
  obtain ⟨t,ht,g,hg,hl,hr⟩ := compact_inverse h hd b.hasCompactSupport.smul_right
  let a := Real.sqrt t
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have eq : t = a*a := (Real.mul_self_sqrt ht.le).symm
  let f := fun x => x + t • h x
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.smul hd)
  refine ⟨fun x => a • f (a⁻¹ • x),fun x => a • g (a⁻¹ • x),
    contDiff_const.smul (hf.comp (contDiff_const.smul contDiff_id)),
    contDiff_const.smul (hg.comp (contDiff_const.smul contDiff_id)),?_,?_,?_⟩
  · intro x
    change a • g (a⁻¹ • a • f (a⁻¹ • x)) = x
    rw [inv_smul_smul₀ ha,show g (f (a⁻¹ • x)) = _ from hl _,smul_inv_smul₀ ha]
  · intro x
    change a • f (a⁻¹ • a • g (a⁻¹ • x)) = x
    rw [inv_smul_smul₀ ha,show f (g (a⁻¹ • x)) = _ from hr _,smul_inv_smul₀ ha]
  · have lim : Tendsto (fun x : E => a⁻¹ • x) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_const.smul continuous_id : Continuous (fun x : E => a⁻¹ • x)).tendsto 0
    filter_upwards [lim.eventually b.eventuallyEq_one] with x hx
    change b (a⁻¹ • x) = 1 at hx
    change a • (a⁻¹ • x + t • b (a⁻¹ • x) • q (a⁻¹ • x)) = x + q x
    rw [hx,one_smul,hq,smul_add,smul_inv_smul₀ ha,smul_smul,smul_smul]
    congr 1
    rw [show a * t * (a⁻¹ * a⁻¹ * a⁻¹) = 1 by rw [eq]; field_simp,one_smul]

def cubicTerm (C : Array4) (a : Idx) : F :=
  radial fun i => radial fun j => radial fun k => scalar (C a i j k / 6)

def degreeThree (C : Array4) (x : V) : V := fun a => point x (cubicTerm C a)

theorem cubic_homogeneous (C : Array4) (t : ℝ) (x : V) :
    degreeThree C (t • x) = (t*t*t) • degreeThree C x := by
  funext a
  have h (p : V) (f : Idx → F) : point p (radial f) = ∑ i, p i * point p (f i) := by
    rw [radial,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
  have k (p : V) (r : ℝ) : point p (scalar r) = r := rfl
  simp only [degreeThree,cubicTerm,h,k,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

theorem cubic_third {C : Array4} (hc : Cubic C) (a i j k : Idx) :
    atZero (D i (D j (D k (cubicTerm C a)))) = C a i j k := by
  simp only [cubicTerm,radial_third,radial_second,radial_first,value_scalar]
  rw [← hc.1 a i k j,← hc.1 a j k i,← hc.1 a i j k]
  rw [← hc.2 a j i k,← hc.1 a i j k,hc.2 a i j k]
  ring

def CubicAt (X : Chart) (C : Array4) : Prop :=
  X.f 0 = 0 ∧ X.linear = 1 ∧
    (∀ a i j, atZero (D i (X.overlap.J a j)) = 0) ∧
    ∀ a i j k, atZero (D i (D j (X.overlap.J a k))) = C a i j k

theorem cubic_chart {C : Array4} (hc : Cubic C) : ∃ X : Chart, X.CubicAt C := by
  have cs : ContDiff ℝ ∞ (degreeThree C) :=
    contDiff_pi.mpr fun i => Curvature.smooth_contDiff (cubicTerm C i)
  obtain ⟨f,g,hf,hg,l,r,h⟩ := cubic_extension _ cs (cubic_homogeneous C)
  let X : Chart := ⟨f,g,hf,hg,l,r⟩
  have e (a : Idx) : (X.coords a).val =ᶠ[𝓝 (0 : V)]
      (AntiDeSitter.coord a + cubicTerm C a : F).val := by
    filter_upwards [h] with x hx
    exact congrFun hx a
  refine ⟨X,?_,?_,?_,?_⟩
  · funext a
    change atZero (X.coords a) = 0
    have v : atZero (X.coords a) = atZero (AntiDeSitter.coord a + cubicTerm C a) :=
      (e a).eq_of_nhds
    rw [v,map_add,cubicTerm,radial_origin,add_zero]
    rfl
  · ext a i
    change atZero (D i (X.coords a)) = _
    have d : atZero (D i (X.coords a)) =
        atZero (D i (AntiDeSitter.coord a + cubicTerm C a)) :=
      (germ_partial _ _ (e a) i).eq_of_nhds
    rw [d,map_add,map_add,cubicTerm,radial_first,radial_origin,add_zero]
    simp [D,AntiDeSitter.coord_deriv,Matrix.one_apply]
  · intro a i j
    change atZero (D i (D j (X.coords a))) = 0
    have d : atZero (D i (D j (X.coords a))) =
        atZero (D i (D j (AntiDeSitter.coord a + cubicTerm C a))) :=
      (germ_partial _ _ (germ_partial _ _ (e a) j) i).eq_of_nhds
    rw [d,map_add,map_add,map_add,cubicTerm,radial_second,radial_first,radial_first,
      radial_origin,radial_origin]
    simp [D,AntiDeSitter.coord_deriv,apply_ite]
  · intro a i j k
    change atZero (D i (D j (D k (X.coords a)))) = _
    have d : atZero (D i (D j (D k (X.coords a)))) =
        atZero (D i (D j (D k (AntiDeSitter.coord a + cubicTerm C a)))) :=
      (germ_partial _ _ (germ_partial _ _ (germ_partial _ _ (e a) k) j) i).eq_of_nhds
    rw [d,map_add,map_add,map_add,map_add,cubic_third hc]
    simp [D,AntiDeSitter.coord_deriv,apply_ite]

end Chart
end
end Theory.EinsteinGeometry
