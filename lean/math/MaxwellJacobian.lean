import math.MaxwellJets

/-!
# Spatial coordinate changes preserving the time projection
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
abbrev Transition := Space → Space

def liftSpace (φ : Transition) : Event → Event := fun p => (p.1,φ p.2)

def jac (φ : Transition) (x : Space) : Mat :=
  of fun i k => fderiv ℝ φ x (unit k) i

def compose3 (φ : Transition) (u : Triplet) : Triplet :=
  fun i => u i ∘ liftSpace φ

def liftMat (N : Space → Mat) : Array3 := fun p => N p.2

def coframe (φ : Transition) := liftMat fun x => (jac φ x)ᵀ

def adj (φ : Transition) := liftMat fun x => (jac φ x).adjugate

variable {φ : Transition} {p : Event} {u : Triplet} {f : Scalar}

theorem lift_smooth (h : ContDiffAt ℝ ∞ φ p.2) : ContDiffAt ℝ ∞ (liftSpace φ) p :=
  contDiffAt_fst.prodMk (h.comp p contDiffAt_snd)

theorem compose3_smooth (h : ContDiffAt ℝ ∞ φ p.2) (hu : RegularAt u (liftSpace φ p)) :
    RegularAt (compose3 φ u) p := fun i => (hu i).comp p (lift_smooth h)

theorem jac_smooth (h : ContDiffAt ℝ ∞ φ p.2) (i k) :
    ContDiffAt ℝ ∞ (fun x => jac φ x i k) p.2 := by
  have c : ContDiffAt ℝ ∞ (fun x => fderiv ℝ φ x (unit k)) p.2 :=
    (h.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact contDiffAt_pi.mp c i

theorem coframe_smooth (h : ContDiffAt ℝ ∞ φ p.2) : Smooth3At (coframe φ) p :=
  fun i j => (jac_smooth h j i).comp p contDiffAt_snd

theorem axes (x : Space) : ((0,x) : Event) = ∑ i, x i • axis i := by
  ext i <;> simp [axis,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

theorem dir_lift (h : ContDiffAt ℝ ∞ φ p.2) (hf : ContDiffAt ℝ ∞ f (liftSpace φ p)) (d) :
    dir d (f ∘ liftSpace φ) p =
      fderiv ℝ f (liftSpace φ p) (d.1,fderiv ℝ φ p.2 d.2) := by
  have k := hasFDerivAt_fst (𝕜:=ℝ) (p:=p) |>.prodMk
    (((h.differentiableAt (by simp)).hasFDerivAt).comp p hasFDerivAt_snd)
  exact congrArg (fun D : Event →L[ℝ] ℝ => D d)
    (((hf.differentiableAt (by simp)).hasFDerivAt.comp p k).fderiv)

theorem diff_time (h : ContDiffAt ℝ ∞ φ p.2) (hu : RegularAt u (liftSpace φ p)) :
    eval3 (diff T (compose3 φ u)) p = eval3 (diff T u) (liftSpace φ p) := by
  ext i
  rw [eval3,diff,compose3,dir_lift h (hu i),show T.2 = 0 from rfl,map_zero]
  rfl

theorem diff_space (h : ContDiffAt ℝ ∞ φ p.2) (hu : RegularAt u (liftSpace φ p)) (i k) :
    dir (axis k) (compose3 φ u i) p =
      ∑ j, jac φ p.2 j k * dir (axis j) (u i) (liftSpace φ p) := by
  rw [compose3,dir_lift h (hu i),show (axis k).1 = 0 from rfl,axes,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem adj_entry (J : Mat) (i j) :
    J.adjugate i j = (Jᵀ (i+1) ⨯₃ Jᵀ (i+2)) j := by
  rw [adjugate_fin_three,cross_apply]
  fin_cases i <;> fin_cases j <;>
    simp [show (2:Index)+1=0 from rfl,show (2:Index)+2=1 from rfl,
      show (1:Index)+2=0 from rfl,show (1:Index)+1=2 from rfl] <;> ring

theorem adj_smooth (h : ContDiffAt ℝ ∞ φ p.2) (i j) :
    ContDiffAt ℝ ∞ (fun x => (jac φ x).adjugate i j) p.2 := by
  simp only [adj_entry,cross_at,transpose_apply]
  exact ((jac_smooth h _ _).mul (jac_smooth h _ _)).sub
    ((jac_smooth h _ _).mul (jac_smooth h _ _))

theorem adj_at (h : ContDiffAt ℝ ∞ φ p.2) : Smooth3At (adj φ) p :=
  fun i j => (adj_smooth h i j).comp p contDiffAt_snd

theorem adj_time (h : ContDiffAt ℝ ∞ φ p.2) : dmatrix T (adj φ) p = 0 := by
  ext i j
  change fderiv ℝ ((fun x => (jac φ x).adjugate i j) ∘ Prod.snd) p T = 0
  rw [fderiv_comp p ((adj_smooth h i j).differentiableAt (by simp))
    differentiableAt_snd,hasFDerivAt_snd.fderiv]
  change fderiv ℝ _ p.2 0 = 0
  exact map_zero _

theorem jac_second (h : ContDiffAt ℝ ∞ φ p.2) (i j k) :
    dir (axis k) (fun q => coframe φ q i j) p =
      fderiv ℝ (fderiv ℝ φ) p.2 (unit k) (unit i) j := by
  have h' := ((h.fderiv_right (show ∞ + 1 ≤ (∞:ℕ∞ω) by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (unit i) p.2)
  have g := ((hasFDerivAt_apply j _).comp _ h').comp p hasFDerivAt_snd
  refine (congrArg (fun D : Event →L[ℝ] ℝ => D (axis k)) g.fderiv).trans ?_
  simp [axis,unit]

theorem curl_jac (h : ContDiffAt ℝ ∞ φ p.2) : curlMatrix (coframe φ) p = 0 := by
  ext i j
  simp only [curlMatrix,of_apply,jac_second h,Matrix.zero_apply,sub_eq_zero]
  exact congrFun ((h.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq _ _) j


end
end Theory.CurvedMaxwell
