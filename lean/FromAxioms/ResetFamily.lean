import FromAxioms.ResetFinite

/-!
# Bounded families of finite-mode operators

For a finite set of tests take its exact vacuum representation. We
will identify two families if they agree on all sufficiently large
sets of tests. The bounds here ensure that expectations have finite
limits along any ultrafilter refining that order.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

namespace Family

abbrev Index := Finset H

def model (i : Index) : Rep := (finite_vacuum i i.finite_toSet).choose

theorem represents (i : Index) : VacuumOn (model i) i :=
  (finite_vacuum i i.finite_toSet).choose_spec

abbrev Operators := ∀ i, (model i).A

def sq (M : Rep) (x : M.A) := (M.ω (star x * x)).re

theorem sq_pos (M : Rep) (x : M.A) : 0 ≤ sq M x := by
  obtain ⟨t,ht,h⟩ := M.pos x
  rwa [sq,h,Complex.ofReal_re]

theorem sq_add (M : Rep) (x y : M.A) :
    sq M (x+y) ≤ 2 * sq M x + 2 * sq M y := by
  have h := sq_pos M (x-y)
  simp only [sq,star_add,star_sub,add_mul,mul_add,sub_mul,mul_sub,map_add,map_sub,
    Complex.add_re,Complex.sub_re] at h ⊢
  linarith

theorem sq_scale (M : Rep) (x : M.A) (r : ℂ) :
    sq M (r • x) = Complex.normSq r * sq M x := by
  simp only [sq,star_smul,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,← mul_assoc,
    Complex.star_def]
  rw [mul_comm r,← Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul]

theorem sq_car (M : Rep) (x z : M.A) (r : ℂ)
    (h : x*star x + star x*x = r • (1:M.A)) :
    sq M (x*z) + sq M (star x*z) = r.re * sq M z := by
  have he := congrArg (fun t => M.ω (star z * t * z)) h
  obtain ⟨a,_,ha⟩ := M.pos z
  simp only [add_mul,mul_add,map_add,mul_smul_comm,smul_mul_assoc,mul_one,map_smul,
    smul_eq_mul,mul_assoc,ha] at he
  rw [add_comm] at he
  simp only [sq,star_mul,star_star,mul_assoc,← Complex.add_re,he,ha,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]

def controlled (X : Operators) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ z : (model i).A,
    sq (model i) (X i * z) ≤ C * sq (model i) z

theorem controlled.add {X Y : Operators} (h : controlled X) (k : controlled Y) :
    controlled (X+Y) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  refine ⟨2*C+2*D,by positivity,?_⟩
  filter_upwards [h,k] with i hi ki
  intro z
  rw [Pi.add_apply,add_mul]
  apply (sq_add _ _ _).trans
  linarith [hi z,ki z]

theorem controlled.mul {X Y : Operators} (h : controlled X) (k : controlled Y) :
    controlled (X*Y) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  refine ⟨C*D,mul_nonneg hc hd,?_⟩
  filter_upwards [h,k] with i hi ki
  intro z
  rw [Pi.mul_apply,mul_assoc,mul_assoc C]
  exact (hi _).trans (mul_le_mul_of_nonneg_left (ki z) hc)

theorem scalar (r : ℂ) : controlled (algebraMap ℂ Operators r) := by
  refine ⟨Complex.normSq r,Complex.normSq_nonneg r,Eventually.of_forall fun i z => ?_⟩
  rw [Algebra.algebraMap_eq_smul_one,Pi.smul_apply,Pi.one_apply,smul_mul_assoc,one_mul,
    sq_scale]

def bounded : StarSubalgebra ℂ Operators where
  carrier := {X | controlled X ∧ controlled (star X)}
  mul_mem' {x y} hx hy := ⟨hx.1.mul hy.1,by rw [star_mul]; exact hy.2.mul hx.2⟩
  add_mem' {x y} hx hy := ⟨hx.1.add hy.1,by rw [star_add]; exact hx.2.add hy.2⟩
  algebraMap_mem' r := ⟨scalar r,by rw [← algebraMap_star_comm]; exact scalar _⟩
  star_mem' {x} hx := ⟨hx.2,by rw [star_star]; exact hx.1⟩

theorem contains (u : H) : ∀ᶠ i : Index in atTop, u ∈ i := by
  filter_upwards [eventually_ge_atTop ({u} : Index)] with i hi
  exact hi (Finset.mem_singleton_self u)

theorem mode_mem (u : H) : (fun i => (model i).create u) ∈ bounded := by
  have hr : 0 ≤ (⟪u,u⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ) (x := u)
  constructor
  · refine ⟨_,hr,?_⟩
    filter_upwards [contains u] with i hi
    intro z
    exact (le_add_of_nonneg_right (sq_pos _ _)).trans_eq
      (sq_car _ _ z _ ((represents i).car u hi u hi))
  · refine ⟨_,hr,?_⟩
    filter_upwards [contains u] with i hi
    intro z
    exact (le_add_of_nonneg_left (sq_pos _ _)).trans_eq
      (sq_car _ _ z _ ((represents i).car u hi u hi))

def creator : H →ₗ[ℂ] bounded where
  toFun u := ⟨_,mode_mem u⟩
  map_add' u v := Subtype.ext (funext fun i => map_add (model i).create u v)
  map_smul' r u := Subtype.ext (funext fun i => map_smul (model i).create r u)

end Family


end
end FromAxioms.LocalReset
