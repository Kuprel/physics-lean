import math.WilsonSpin
import math.WilsonPower

/-!
# The angular dependence of a stress correlation

The time-time component at both insertions is a polynomial of degree
at most two in the squared spatial distance on each sphere. Reflection
in a hyperplane switches two equal-length vectors. This allows us to
use one spatial direction throughout the computation.
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes
open scoped InnerProductSpace
namespace Quartic

variable {i t : Index} {x y : V} {r s : ℝ} {F : V → ℝ}

/-- Only the transformation rule of the selected component is used. -/
def Covariant (t : Index) (F : V → ℝ) :=
  ∀ x : V, x ≠ 0 → ∃ Q : Tensor, ∀ R : Orthogonal, F (rot R⁻¹ x) = test t R Q

open Matrix Submodule in
theorem switch (h : ‖x‖ = ‖y‖) :
    ∃ R : Orthogonal, rot R x = y ∧ rot R y = x ∧
      ∀ v, ⟪x,v⟫_ℝ = ⟪y,v⟫_ℝ → rot R v = v := by
  let L := (ℝ ∙ (x-y))ᗮ.reflection
  let M : Square := toEuclideanLin.symm L.toLinearEquiv.toLinearMap
  have e : toEuclideanLin M = L.toLinearEquiv.toLinearMap := LinearEquiv.apply_symm_apply ..
  have u : M ∈ Matrix.unitaryGroup Index ℝ := by
    apply mem_unitaryGroup_iff'.mpr
    change Mᴴ * M = 1
    apply toEuclideanLin.injective
    ext a : 1
    rw [product,toEuclideanLin_conjTranspose_eq_adjoint,e,identity_apply]
    apply ext_inner_left ℝ
    intro b
    rw [LinearMap.adjoint_inner_right]
    exact L.inner_map_map b a
  have k (z : V) : rot ⟨M,u⟩ z = L z := by rw [rot,e]; rfl
  have b : L x = y := reflection_sub h
  refine ⟨⟨M,u⟩,(k x).trans b,(k y).trans ?_,fun v p => (k v).trans ?_⟩
  · rw [← b]
    exact reflection_reflection _ _
  apply reflection_mem_subspace_eq_self
  rw [mem_orthogonal_singleton_iff_inner_right,inner_sub_left,p,sub_self]

theorem column_entry (R : Orthogonal) (i t : Index) : R.val i t = rot R (axis t) i := by
  simp [rot,axis,Matrix.toEuclideanLin,Matrix.toLpLin_apply]

theorem inverse_of_move {R : Orthogonal} (p : rot R x = y) : rot R⁻¹ y = x := by
  rw [← p,rot,rot,← product,Matrix.UnitaryGroup.inv_val,
    Matrix.mem_unitaryGroup_iff'.mp R.property,identity_apply]

theorem same (h : Covariant t F) (p : x ≠ 0) (a : ‖x‖ = ‖y‖) (b : x t = y t) :
    F y = F x := by
  obtain ⟨R,_,v,w⟩ := switch a
  have f := w (axis t) (by simpa only [dot_axis] using b)
  obtain ⟨Q,q⟩ := h x p
  have e := q R
  rw [inverse_of_move v] at e
  have k := q 1
  rw [inv_one,show rot (1:Orthogonal) x = x from identity_apply _] at k
  have j (i : Index) : R.val i t = (1:Orthogonal).val i t := by
    rw [column_entry,column_entry,f,show rot (1:Orthogonal) (axis t) = axis t from identity_apply _]
  simp only [e,k,test,j]

def space (t : Index) (x : V) := ‖x‖^2 - (x t)^2

theorem space_eq (t : Index) (x : V) : space t x = ∑ i ∈ side t, (x i)^2 := by
  unfold space
  rw [EuclideanSpace.norm_sq_eq,side,Finset.sum_erase_eq_sub (Finset.mem_univ t)]
  simp [Real.norm_eq_abs,sq_abs]

theorem space_nonneg (t : Index) (x : V) : 0 ≤ space t x := by
  rw [space_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

def point (t i : Index) (u s : ℝ) := spine t u + s • axis i

theorem point_time (a : i ∈ side t) (u s : ℝ) : point t i u s t = u := by
  simp [point,axis,(side_iff.mp a).symm]

theorem point_norm (a : i ∈ side t) (u s : ℝ) : ‖point t i u s‖^2 = u^2+s^2 := by
  rw [point,spine,norm_add_sq_real]
  have k : ⟪axis t,axis i⟫_ℝ = 0 := by rw [axis_dot]; simp [axis,(side_iff.mp a).symm]
  simp [real_inner_smul_left,real_inner_smul_right,k,norm_smul,Real.norm_eq_abs,sq_abs]

theorem point_space (a : i ∈ side t) (u s : ℝ) : space t (point t i u s) = s^2 := by
  rw [space,point_norm a,point_time a,add_sub_cancel_left]

def evaluate (t i : Index) (u s : ℝ) (Q : Tensor) :=
  let f := fun g : Index → ℝ => u*g t + s*g i
  f fun j => f fun k => f fun l => f fun m => Q j k l m

theorem four (R : Orthogonal) {u s : ℝ} (h : rot R (axis t) = point t i u s)
    (Q : Tensor) : test t R Q = evaluate t i u s Q := by
  have e (f : Index → ℝ) : ∑ j, R.val j t * f j = u*f t + s*f i := by
    simp only [column_entry,h]
    simp [point,spine,axis,add_mul,Finset.sum_add_distrib,
      ite_mul,mul_ite,eq_comm]
  simp only [test,mul_assoc,← Finset.mul_sum,e,evaluate]

def mixed (t i : Index) (Q : Tensor) :=
  Q t t i i + Q t i t i + Q t i i t + Q i t t i + Q i t i t + Q i i t t

theorem average (t i : Index) (Q : Tensor) (u s : ℝ) :
    evaluate t i u s Q + evaluate t i u (-s) Q =
      2*(u^4*Q t t t t + u^2*s^2*mixed t i Q + s^4*Q i i i i) := by
  unfold evaluate mixed
  ring

theorem point_test (a : i ∈ side t) (p : 0 < r) {u : ℝ} (e : u^2+s^2 = r^2)
    {Q : Tensor} (q : ∀ R : Orthogonal, F (rot R⁻¹ (spine t r)) = test t R Q) :
    F (point t i u s) = evaluate t i (u/r) (s/r) Q := by
  let v := point t i (u/r) (s/r)
  have b : ‖axis t‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [axis_norm,point_norm a,div_pow,div_pow,← add_div,e,div_self (by positivity),one_pow]
  obtain ⟨R,h,k,_⟩ := switch b
  have d : rot R (point t i u s) = spine t r := by
    rw [show point t i u s = r • v by
      simp only [v,point,spine,smul_add,smul_smul,mul_div_cancel₀ _ p.ne'],map_smul,k]
    rfl
  rw [← inverse_of_move d,q,four R h]

/-- The coefficients on a sphere are common to every spatial direction. -/
theorem sphere (h : Covariant t F) (a : i ∈ side t) (p : 0 < r) :
    ∃ b c : ℝ, ∀ x : V, ‖x‖ = r →
      F x = value t F r + b*space t x + c*(space t x)^2 := by
  have j : spine t r ≠ 0 := fun e => by simpa [e,above] using spine_above t p
  obtain ⟨Q,q⟩ := h _ j
  have start : value t F r = Q t t t t := by
    have b := q 1
    rw [inv_one,show rot (1:Orthogonal) (spine t r) = spine t r from identity_apply _] at b
    simpa [test,Matrix.one_apply,ite_mul,mul_ite,value] using b
  refine ⟨(mixed t i Q - 2*Q t t t t)/r^2,(Q t t t t - mixed t i Q + Q i i i i)/r^4,?_⟩
  intro x hx
  let d := Real.sqrt (space t x)
  have v : d^2 = space t x := Real.sq_sqrt (space_nonneg _ _)
  have u : (x t)^2+d^2 = r^2 := by rw [v,space,hx]; ring
  have k (s : ℝ) (z : s^2 = d^2) :
      F x = evaluate t i (x t/r) (s/r) Q := by
    have ne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ p)
    have b : (x t)^2+s^2 = r^2 := by rwa [z]
    have y : ‖x‖ = ‖point t i (x t) s‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [point_norm a,hx,b]
    exact (same h ne y (point_time a (x t) s).symm).symm.trans (point_test a p b q)
  have e := average t i Q (x t/r) (d/r)
  rw [← neg_div,← k d rfl,← k (-d) (neg_sq _)] at e
  rw [start,← v]
  rw [div_pow,div_pow,div_pow,div_pow,show (x t)^4 = ((x t)^2)^2 by ring,
    show (x t)^2 = r^2-d^2 by linarith only [u]] at e
  field_simp at e ⊢
  linarith only [e]

theorem ray (a : i ∈ side t) {z : ℝ} (p : 0 ≤ z) (q : z < 1) :
    ∃ v ∈ above t, ∀ r : ℝ, 0 < r → ‖r • v‖ = r ∧ space t (r • v) = z*r^2 := by
  let v := point t i (Real.sqrt (1-z)) (Real.sqrt z)
  have b : 0 < 1-z := sub_pos.mpr q
  have u : v t = Real.sqrt (1-z) := point_time a _ _
  have e : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [point_norm a,Real.sq_sqrt b.le,Real.sq_sqrt p,one_pow,sub_add_cancel]
  refine ⟨v,show 0 < v t by rw [u]; exact Real.sqrt_pos.mpr b,?_⟩
  intro r h
  have k : ‖r • v‖ = r := by rw [norm_smul,e,mul_one,Real.norm_of_nonneg h.le]
  refine ⟨k,?_⟩
  rw [space,k,PiLp.smul_apply,u,smul_eq_mul,mul_pow,Real.sq_sqrt b.le]
  ring

def Expansion (t : Index) (F : V → ℝ) (B C : ℝ → ℝ) :=
  ∀ x ∈ above t, F x = value t F ‖x‖ + B ‖x‖ * space t x + C ‖x‖ * (space t x)^2

theorem norm_pos (p : x ∈ above t) : 0 < ‖x‖ := by
  apply norm_pos_iff.mpr
  rintro rfl
  exact lt_irrefl (0:ℝ) p

/-- Interpolate on two fixed rays to obtain differentiable coefficients,
without requiring any regularity of the tensor witness in Covariant. -/
theorem expansion (h : Covariant t F) (w : Regular t F) :
    ∃ B C : ℝ → ℝ, Expansion t F B C ∧
      ∀ r, 0 < r → DifferentiableAt ℝ B r ∧ DifferentiableAt ℝ C r := by
  obtain ⟨i,a⟩ := Finset.card_pos.mp (by rw [card_side]; decide : 0 < (side t).card)
  obtain ⟨v,p,d⟩ := ray a (show 0 ≤ (1:ℝ)/4 by norm_num) (by norm_num)
  obtain ⟨u,q,e⟩ := ray a (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  let A := value t F
  let f := fun r : ℝ => F (r • v)
  let g := fun r : ℝ => F (r • u)
  let B := fun r : ℝ => (8*f r - 2*g r - 6*A r)/r^2
  let C := fun r : ℝ => 8*(g r - 2*f r + A r)/r^4
  refine ⟨B,C,?_,?_⟩
  · intro x b
    have hr := norm_pos b
    obtain ⟨j,k,l⟩ := sphere h a hr
    have y : f ‖x‖ = A ‖x‖ + j*(1/4*‖x‖^2) + k*(1/4*‖x‖^2)^2 := by
      rw [show f ‖x‖ = _ from l _ (d _ hr).1,(d _ hr).2]
    have z : g ‖x‖ = A ‖x‖ + j*(1/2*‖x‖^2) + k*(1/2*‖x‖^2)^2 := by
      rw [show g ‖x‖ = _ from l _ (e _ hr).1,(e _ hr).2]
    rw [l x rfl]
    dsimp only [B,C]
    rw [y,z]
    unfold A
    field_simp
    ring
  intro r b
  have diff_ray (z : V) (vz : z ∈ above t) :
      DifferentiableAt ℝ (fun r : ℝ => F (r • z)) r := by
    have g : r • z ∈ above t := by
      simpa only [above,mem_ofPred_eq,PiLp.smul_apply,smul_eq_mul] using
        mul_pos b (show 0 < z t from vz)
    exact (diff (w _ g)).comp r (differentiableAt_id.smul_const z)
  have df : DifferentiableAt ℝ f r := diff_ray v p
  have dg : DifferentiableAt ℝ g r := diff_ray u q
  have da : DifferentiableAt ℝ A r := (spine_deriv w b).differentiableAt
  unfold B C
  constructor <;> fun_prop (disch := positivity)

end Quartic
end
end Theory.WilsonLaplace
