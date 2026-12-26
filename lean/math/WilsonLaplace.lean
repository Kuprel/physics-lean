import math.WilsonJet
import math.WilsonAxes

/-!
# Radial identities from a divergence equation and infinitesimal rotations
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes
open scoped ContDiff

abbrev Index := Fin 4
abbrev V := Vec Index

def above (t : Index) := {x : V | 0 < x t}
def side (t : Index) := Finset.univ.erase t

def D (i : Index) (F : V → ℝ) := dir (axis i) F
def L (t : Index) (F : V → ℝ) (x : V) := ∑ i ∈ side t, D i (D i F) x
def Euler (t : Index) (F : V → ℝ) (x : V) := ∑ i ∈ side t, x i * D i F x
def spine (t : Index) (r : ℝ) := r • axis t

variable {i j t : Index} {F G : V → ℝ} {x : V} {r : ℝ}

theorem coord (i : Index) : ContDiff ℝ ∞ (fun x : V => x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff

theorem up_open (t : Index) : IsOpen (above t) :=
  isOpen_lt continuous_const (coord t).continuous

theorem side_iff : i ∈ side t ↔ i ≠ t := by simp [side]

@[simp] theorem card_side (t : Index) : (side t).card = 3 := by
  simp [side,Finset.card_erase_of_mem]

@[simp] theorem spine_self (t : Index) (r : ℝ) : spine t r t = r := by simp [spine,axis]

theorem spine_side (h : i ∈ side t) (r : ℝ) : spine t r i = 0 := by
  simp [spine,axis,side_iff.mp h]

theorem spine_above (t : Index) (p : 0 < r) : spine t r ∈ above t := by simp [above,p]

def Regular (t : Index) (F : V → ℝ) := ∀ x ∈ above t, ContDiffAt ℝ ∞ F x

theorem Regular.d (h : Regular t F) (i : Index) : Regular t (D i F) :=
  fun _ p => smooth _ (h _ p)

theorem Regular.lap (h : Regular t F) : Regular t (L t F) :=
  fun _ p => ContDiffAt.sum fun i _ => (h.d i |>.d i) _ p

theorem d_same (a : F =ᶠ[𝓝 x] G) (i : Index) : D i F x = D i G x := by
  unfold D dir
  rw [a.fderiv_eq]

theorem d_swap (a : ContDiffAt ℝ ∞ F x) (i j : Index) : D i (D j F) x = D j (D i F) x :=
  commute _ _ a

theorem d_sum (i : Index) (s : Finset Index) {B : Index → V → ℝ}
    (a : ∀ j ∈ s, ContDiffAt ℝ ∞ (B j) x) :
    D i (fun y => ∑ j ∈ s, B j y) x = ∑ j ∈ s, D i (B j) x := by
  simp only [D,dir,fderiv_fun_sum (fun j h => diff (a j h)),sum_apply]

theorem d_add (i : Index) (a : ContDiffAt ℝ ∞ F x) (b : ContDiffAt ℝ ∞ G x) :
    D i (fun y => F y + G y) x = D i F x + D i G x := by
  simp only [D,dir,fderiv_fun_add (diff a) (diff b),add_apply]

theorem d_const (i : Index) (c : ℝ) (a : ContDiffAt ℝ ∞ F x) :
    D i (fun y => c*F y) x = c*D i F x := by
  simp [D,dir,fderiv_fun_mul (differentiableAt_const c) (diff a)]

theorem d_coord (i j : Index) (a : ContDiffAt ℝ ∞ F x) :
    D i (fun y : V => y j * F y) x = x j * D i F x + if j = i then F x else 0 := by
  have b : fderiv ℝ (fun y : V => y j) x = EuclideanSpace.proj j :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt.fderiv
  simp only [D,dir,fderiv_fun_mul (diff (coord j).contDiffAt) (diff a),b,
    add_apply,smul_apply,smul_eq_mul]
  by_cases e : j = i <;> simp [axis,e]

theorem d2_swap (h : Regular t F) (p : x ∈ above t) (i j : Index) :
    D i (D j (D j F)) x = D j (D j (D i F)) x := by
  rw [d_swap (h.d j x p) i]
  exact d_same ((up_open t).eventually_mem p |>.mono fun y b => d_swap (h y b) i j) _

theorem d_lap (h : Regular t F) (p : x ∈ above t) (i : Index) :
    D i (L t F) x = L t (D i F) x := by
  unfold L
  rw [d_sum i (side t) (B:=fun j => D j (D j F))
    (fun j _ => (h.d j |>.d j) _ p)]
  exact Finset.sum_congr rfl fun j _ => d2_swap h p i j

theorem Regular.euler (h : Regular t F) : Regular t (Euler t F) := by
  intro x p
  unfold Euler
  exact ContDiffAt.sum (f:=fun j y => y j * D j F y)
    fun j _ => ((coord j).contDiffAt).mul (h.d j x p)

theorem d_euler (h : Regular t F) (p : x ∈ above t) (b : i ∈ side t) :
    D i (Euler t F) x = Euler t (D i F) x + D i F x := by
  unfold Euler
  rw [d_sum i (side t) (B:=fun j y => y j * D j F y)
    (fun j _ => (coord j).contDiffAt.mul (h.d j _ p))]
  simp only [d_coord i _ (h.d _ _ p),d_swap (h x p) i,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' _ i (fun j => D j F x),ite_eq_left b]

theorem euler_axis (t : Index) (F : V → ℝ) (r : ℝ) : Euler t F (spine t r) = 0 :=
  Finset.sum_eq_zero fun _ a => by rw [spine_side a,zero_mul]

theorem d2_euler (h : Regular t F) (p : 0 < r) (b : i ∈ side t) :
    D i (D i (Euler t F)) (spine t r) = 2*D i (D i F) (spine t r) := by
  have q := spine_above t p
  have a : D i (Euler t F) =ᶠ[𝓝 (spine t r)]
      fun y => Euler t (D i F) y + D i F y :=
    ((up_open t).eventually_mem q).mono fun _ w => d_euler h w b
  rw [d_same a,d_add _ ((h.d i).euler _ q) (h.d i _ q),d_euler (h.d i) q b,euler_axis]
  ring


/-- Infinitesimal rotations in each coordinate plane and vanishing
divergence in the distinguished column. -/
structure Balance (t : Index) (F : V → ℝ) (P : Index → V → ℝ) : Prop where
  regular : Regular t F
  components : ∀ i, Regular t (P i)
  rotate : ∀ x ∈ above t, ∀ i ∈ side t,
    x t * D i F x = x i * D t F x + (-4) * P i x
  conserve : ∀ x ∈ above t, (∑ i ∈ side t, D i (P i) x) + D t F x = 0

variable {P : Index → V → ℝ}

theorem Balance.second (h : Balance t F P) (p : x ∈ above t) (b : i ∈ side t) :
    x t * D i (D i F) x = x i * D i (D t F) x + D t F x + (-4) * D i (P i) x := by
  have a : (fun y : V => y t * D i F y) =ᶠ[𝓝 x]
      fun y => y i * D t F y + (-4) * P i y :=
    ((up_open t).eventually_mem p).mono fun _ q => h.rotate _ q i b
  have e := d_same a i
  rw [d_coord _ _ (h.regular.d i x p),ite_eq_right (side_iff.mp b).symm,add_zero,
    d_add _ ((coord i).contDiffAt.mul (h.regular.d t x p))
      (contDiffAt_const.mul (h.components i x p)),
    d_coord _ _ (h.regular.d t x p),ite_eq_left rfl,d_const _ _ (h.components i x p)] at e
  exact e

theorem Balance.identity (h : Balance t F P) (p : x ∈ above t) :
    x t * L t F x = 7 * D t F x + Euler t (D t F) x := by
  have a := Finset.sum_congr (s₁:=side t) rfl fun i b => h.second p b
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,card_side] at a
  norm_num at a
  unfold L Euler
  linarith only [a,h.conserve x p]

theorem Balance.axis_first (h : Balance t F P) (p : 0 < r) :
    r * L t F (spine t r) = 7 * D t F (spine t r) := by
  simpa only [spine_self,euler_axis,add_zero] using h.identity (spine_above t p)


theorem Balance.third (h : Balance t F P) (p : x ∈ above t) (b : i ∈ side t) :
    x t * D i (L t F) x = 7 * D i (D t F) x + D i (Euler t (D t F)) x := by
  have a : (fun y : V => y t * L t F y) =ᶠ[𝓝 x]
      fun y => 7 * D t F y + Euler t (D t F) y :=
    ((up_open t).eventually_mem p).mono fun _ q => h.identity q
  have e := d_same a i
  rw [d_coord _ _ (h.regular.lap x p),ite_eq_right (side_iff.mp b).symm,add_zero,
    d_add _ (contDiffAt_const.mul (h.regular.d t x p))
      ((h.regular.d t).euler x p),d_const _ _ (h.regular.d t x p)] at e
  exact e

theorem Balance.fourth (h : Balance t F P) (p : 0 < r) (b : i ∈ side t) :
    r * D i (D i (L t F)) (spine t r) = 9 * D i (D i (D t F)) (spine t r) := by
  have q := spine_above t p
  have a : (fun y : V => y t * D i (L t F) y) =ᶠ[𝓝 (spine t r)]
      fun y => 7 * D i (D t F) y + D i (Euler t (D t F)) y :=
    ((up_open t).eventually_mem q).mono fun _ w => h.third w b
  have e := d_same a i
  rw [d_coord _ _ (h.regular.lap.d i _ q),ite_eq_right (side_iff.mp b).symm,add_zero,spine_self,
    d_add _ (contDiffAt_const.mul ((h.regular.d t).d i _ q))
      ((h.regular.d t).euler.d i _ q),d_const _ _ ((h.regular.d t).d i _ q),
    d2_euler (h.regular.d t) p b] at e
  linarith only [e]

theorem Balance.axis_second (h : Balance t F P) (p : 0 < r) :
    r * L t (L t F) (spine t r) = 9 * D t (L t F) (spine t r) := by
  rw [d_lap h.regular (spine_above t p)]
  have a := Finset.sum_congr (s₁:=side t) rfl fun i b => h.fourth p b
  simp only [← Finset.mul_sum] at a
  exact a

theorem spine_deriv (h : Regular t F) (p : 0 < r) :
    HasDerivAt (fun u => F (spine t u)) (D t F (spine t r)) r := by
  have d : HasDerivAt (spine t) (axis t) r := by
    simpa only [one_smul] using! (hasDerivAt_id' r).smul_const (axis t)
  exact (diff (h _ (spine_above t p))).hasFDerivAt.comp_hasDerivAt r d


end
end Theory.WilsonLaplace
