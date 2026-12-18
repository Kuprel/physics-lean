import math.MaxwellDivergence

/-!
# The homogeneous Maxwell equation and the freedom of local potentials
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

def exterior (U : TensorField) (a b c) :=
  der4 a (coeff U b c) + der4 b (coeff U c a) + der4 c (coeff U a b)

def Closed (U : TensorField) := ∀ a b c, exterior U a b c = 0

theorem repeat_zero (e b : Triplet) (i j) : exterior (pairField e b) i i j = 0 := by
  have sk (a c) : coeff (pairField e b) c a = -coeff (pairField e b) a c := by
    funext p
    exact congrArg (fun M : Tensor => M a c) (skew_lowered (eval3 e p) (eval3 b p))
  have d : coeff (pairField e b) i i = 0 := by
    cases i with
    | inl a => cases a; rfl
    | inr k => exact pair_ii e b k
  rw [exterior,sk i j,d,der4,der4,dir_opp,dir_null,add_neg_cancel,zero_add]

theorem cycle_zero {U : TensorField} {a b c} (h : exterior U a b c = 0) :
    exterior U b c a = 0 := by
  unfold exterior at *
  rw [← h]
  abel

theorem swap_zero {e b : Triplet} {i j k} (h : exterior (pairField e b) i j k = 0) :
    exterior (pairField e b) i k j = 0 := by
  have sk (a c) : coeff (pairField e b) c a = -coeff (pairField e b) a c := by
    funext p
    exact congrArg (fun M : Tensor => M a c) (skew_lowered (eval3 e p) (eval3 b p))
  rw [exterior,sk j k,sk i j,sk k i]
  simp only [der4,dir_opp]
  unfold exterior der4 at h
  rw [← neg_zero,← h]
  abel

theorem xyz (e b : Triplet) :
    exterior (pairField e b) (spaceIdx 2) (spaceIdx 1) (spaceIdx 0) = div b := by
  have m (i : Index) : coeff (pairField e b) (spaceIdx (i+2)) (spaceIdx (i+1)) = b i :=
    funext fun _ => magnetic ..
  unfold exterior
  rw [div,Fin.sum_univ_three,show coeff _ (spaceIdx 1) (spaceIdx 0) = b 2 from m 2,
    show coeff _ (spaceIdx 0) (spaceIdx 2) = b 1 from m 1,
    show coeff _ (spaceIdx 2) (spaceIdx 1) = b 0 from m 0]
  simp only [der4,basis4]
  abel

theorem mixed (e b : Triplet) (i : Index) :
    exterior (pairField e b) timeIdx (spaceIdx (i+2)) (spaceIdx (i+1)) =
      dir T (b i) + rot e i := by
  have m : coeff (pairField e b) (spaceIdx (i+2)) (spaceIdx (i+1)) = b i :=
    funext fun _ => magnetic ..
  rw [exterior,m,pair_i0,pair_0i]
  simp only [der4,basis4,timeIdx,dir_opp]
  funext p
  simp only [rot,Pi.add_apply,Pi.neg_apply]
  ring


private theorem four_alt (P : Four → Four → Four → Prop) (d : ∀ i j, P i i j)
    (cy : ∀ {i j k}, P i j k → P j k i) (sw : ∀ {i j k}, P i j k → P i k j)
    (sp : P (spaceIdx 2) (spaceIdx 1) (spaceIdx 0))
    (mix : ∀ i : Index, P timeIdx (spaceIdx (i+2)) (spaceIdx (i+1))) :
    ∀ i j k, P i j k := by
  have tpair (i j : Index) : P timeIdx (spaceIdx i) (spaceIdx j) := by
    fin_cases i <;> fin_cases j
    · exact cy (cy (d ..))
    · exact sw (mix 2)
    · exact mix 1
    · exact mix 2
    · exact cy (cy (d ..))
    · exact sw (mix 0)
    · exact sw (mix 1)
    · exact mix 0
    · exact cy (cy (d ..))
  rintro (⟨⟩|i) (⟨⟩|j) (⟨⟩|k)
  · exact d ..
  · exact d ..
  · exact cy (d ..)
  · exact tpair j k
  · exact cy (cy (d ..))
  · exact cy (cy (tpair k i))
  · exact cy (tpair i j)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact d .. | exact cy (d ..) |
      exact cy (cy (d ..)) |
      exact sp | exact cy sp | exact cy (cy sp) |
      exact sw sp | exact cy (sw sp) |
      exact cy (cy (sw sp))

theorem closed_iff (e b : Triplet) :
    Closed (pairField e b) ↔ div b = 0 ∧ diff T b = -rot e := by
  constructor
  · intro h
    refine ⟨(xyz e b).symm.trans (h _ _ _),funext fun i => ?_⟩
    exact eq_neg_of_add_eq_zero_left ((mixed e b i).symm.trans (h _ _ _))
  rintro ⟨hb,he⟩
  have hxyz := (xyz e b).trans hb
  have m (i) : exterior (pairField e b) timeIdx (spaceIdx (i+2)) (spaceIdx (i+1)) = 0 := by
    rw [mixed,show dir T (b i) = -rot e i from congrFun he i,neg_add_cancel]
  exact four_alt (fun i j k => exterior (pairField e b) i j k = 0) (repeat_zero e b)
    (fun h => cycle_zero h) (fun h => swap_zero h) hxyz m

/-- A local one-form may be chosen independently on each patch. -/
abbrev OneForm := Four → Scalar

def curvature (A : OneForm) : TensorField := fun p =>
  of fun i j => der4 i (A j) p - der4 j (A i) p

def shift (A : OneForm) (χ : Scalar) : OneForm := fun i => A i + der4 i χ

def SmoothForm (A : OneForm) := ∀ i, ContDiff ℝ ∞ (A i)

theorem skew_curvature (A : OneForm) (p) :
    (curvature A p)ᵀ = -curvature A p := by
  ext i j
  simp [curvature]

theorem gauge {A : OneForm} (ha : SmoothForm A) {χ : Scalar} (hχ : ContDiff ℝ ∞ χ) :
    curvature (shift A χ) = curvature A := by
  funext p
  ext i j
  simp only [curvature,shift,der4,of_apply,dir_add (ha _) (smooth_dir _ hχ),
    Pi.add_apply]
  rw [commute hχ (basis4 i) (basis4 j)]
  ring

theorem closed_curvature {A : OneForm} (ha : SmoothForm A) :
    Closed (curvature A) := by
  have h (i j) : coeff (curvature A) i j = dir (basis4 i) (A j) - dir (basis4 j) (A i) := rfl
  intro i j k
  simp only [exterior,h,der4,Retarded.dir_sub (smooth_dir _ (ha _)) (smooth_dir _ (ha _))]
  rw [commute (ha k) (basis4 i) (basis4 j),commute (ha j) (basis4 i) (basis4 k),
    commute (ha i) (basis4 k) (basis4 j)]
  abel


end
end Theory.CurvedMaxwell
