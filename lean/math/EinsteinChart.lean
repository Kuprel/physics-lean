import math.EinsteinDiffeomorphism
import math.EinsteinJetMetric
import math.SmoothCoordinates

/-!
# Smooth coordinate changes with prescribed first and second derivatives

Given the image of the origin, any invertible real matrix and any
vector of symmetric Hessians, build a global smooth change of variables
with exactly those Taylor coefficients. This is a coordinate construction,
independent of any metric.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Curvature Realization
open Lovelock (V Idx)
open scoped ContDiff Topology

structure Chart where
  f : V → V
  g : V → V
  smooth : ContDiff ℝ ∞ f
  invSmooth : ContDiff ℝ ∞ g
  left : Function.LeftInverse g f
  right : Function.RightInverse g f

namespace Chart

abbrev RealMat := Matrix Idx Idx ℝ
abbrev Hess := Idx → RealMat

def coords (X : Chart) : SmoothCoordinates.Coordinates 4 :=
  fun i => ⟨fun u => X.f u i,contDiff_pi.mp X.smooth i⟩

def invCoords (X : Chart) : SmoothCoordinates.Coordinates 4 :=
  fun i => ⟨fun u => X.g u i,contDiff_pi.mp X.invSmooth i⟩

def overlap (X : Chart) : CoordinateChange.Overlap D D :=
  SmoothCoordinates.overlap X.coords X.invCoords X.left

theorem germ_partial (f g : F) (e : f.val =ᶠ[𝓝 (0 : V)] g.val) (i : Idx) :
    (D i f).val =ᶠ[𝓝 (0 : V)] (D i g).val := by
  filter_upwards [e.fderiv (𝕜 := ℝ)] with u hu
  change fderiv ℝ f.val u _ = fderiv ℝ g.val u _
  rw [hu]

def quadratic (H : Hess) (i : Idx) : F :=
  radial fun b => radial fun c => Realization.scalar (H i b c / 2)

def degreeTwo (H : Hess) (x : V) : V := fun i => (quadratic H i).val x

theorem homogeneous (H : Hess) (a : ℝ) (x : V) :
    degreeTwo H (a • x) = (a*a) • degreeTwo H x := by
  funext i
  have value (u : V) (f : Idx → F) : point u (radial f) = ∑ j, u j * point u (f j) := by
    rw [radial,map_sum]
    exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
  change point (a • x) (quadratic H i) = (a*a) * point x (quadratic H i)
  have k (x : V) (t : ℝ) : point x (Realization.scalar t) = t := rfl
  simp only [quadratic,value,k,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem degreeTwo_smooth (H : Hess) : ContDiff ℝ ∞ (degreeTwo H) :=
  contDiff_pi.mpr fun i => smooth_contDiff (quadratic H i)

theorem smooth_mat (B : RealMat) : ContDiff ℝ ∞ (fun x : V => B *ᵥ x) :=
  B.mulVecLin.toContinuousLinearMap.contDiff

theorem polynomial_germ (p : V) (B U : RealMat) (e : B * U = 1) (H : Hess) :
    ∃ X : Chart, X.f =ᶠ[𝓝 0] (fun x => p + (B *ᵥ x + degreeTwo H x)) := by
  let q := fun x => U *ᵥ degreeTwo H x
  have hq : ContDiff ℝ ∞ q := (smooth_mat U).comp (degreeTwo_smooth H)
  have h (a : ℝ) (x : V) : q (a • x) = (a*a) • q x := by
    unfold q
    rw [homogeneous,Matrix.mulVec_smul]
  obtain ⟨f,g,hf,hg,l,r,w⟩ := quadratic_extension q hq h
  let X : Chart :=
    { f := fun x => p + B *ᵥ f x
      g := fun y => g (U *ᵥ (y-p))
      smooth := contDiff_const.add ((smooth_mat B).comp hf)
      invSmooth := hg.comp ((smooth_mat U).comp (contDiff_id.sub contDiff_const))
      left := by
        intro x
        dsimp only
        rw [add_sub_cancel_left,mulVec_mulVec,mul_eq_one_comm.mp e,one_mulVec,l x]
      right := by
        intro y
        dsimp only
        rw [r _,mulVec_mulVec,e,one_mulVec,add_sub_cancel] }
  refine ⟨X,?_⟩
  filter_upwards [w] with x hx
  change p + B *ᵥ f x = _
  change f x = x + U *ᵥ degreeTwo H x at hx
  rw [hx,Matrix.mulVec_add,mulVec_mulVec,e,one_mulVec]

def entry (p : V) (B : RealMat) (H : Hess) (a : Idx) : F :=
  Realization.scalar (p a) +
    (radial (fun i => Realization.scalar (B a i)) + quadratic H a)

theorem entry_value (p : V) (B : RealMat) (H : Hess) (a : Idx) (x : V) :
    point x (entry p B H a) = (p + (B *ᵥ x + degreeTwo H x)) a := by
  rw [entry,map_add,map_add,radial,map_sum]
  simp only [Pi.add_apply,Matrix.mulVec,dotProduct]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (mul_comm _ _)

theorem entry_first (p : V) (B : RealMat) (H : Hess) (a i : Idx) :
    atZero (D i (entry p B H a)) = B a i := by
  simp only [entry,quadratic,map_add,Derivation.map_algebraMap,radial_first,
    radial_origin,value_scalar,zero_add,add_zero]

theorem entry_second (p : V) (B : RealMat) {H : Hess} (hs : ∀ a, (H a).IsSymm)
    (a i j : Idx) : atZero (D i (D j (entry p B H a))) = H a i j := by
  simp only [entry,quadratic,map_add,Derivation.map_algebraMap,map_zero,radial_second,
    radial_first,value_scalar,zero_add,(hs a).apply i j]
  ring

theorem exists_chart (p : V) (B U : RealMat) (e : B * U = 1) (H : Hess) (hs : ∀ a, (H a).IsSymm) :
    ∃ X : Chart, X.f 0 = p ∧ atZero.mapMatrix X.overlap.J = B ∧
      ∀ a i j, atZero (D i (X.overlap.J a j)) = H a i j := by
  obtain ⟨X,h⟩ := polynomial_germ p B U e H
  have germ (a : Idx) : (X.coords a).val =ᶠ[𝓝 (0 : V)] (entry p B H a).val := by
    filter_upwards [h] with x hx
    exact (congrFun hx a).trans (entry_value p B H a x).symm
  refine ⟨X,?_,?_,?_⟩
  · funext a
    exact (germ a).eq_of_nhds.trans
      (show atZero (entry p B H a) = p a by simp [entry,quadratic,radial_origin])
  · ext a i
    exact (germ_partial _ _ (germ a) i).eq_of_nhds.trans (entry_first p B H a i)
  · intro a i j
    exact (germ_partial _ _ (germ_partial _ _ (germ a) j) i).eq_of_nhds.trans
      (entry_second p B hs a i j)

end Chart
end
end Theory.EinsteinGeometry
