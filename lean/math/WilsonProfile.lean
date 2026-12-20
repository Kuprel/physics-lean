import math.WilsonQuartic
import math.WilsonWidth

/-!
# The off-axis stress profile from the axial correlation

Rotation and conservation determine both angular coefficients from
ordinary time derivatives of the axial correlation. The proof uses
only first derivatives of the coefficients.
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace.Quartic
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes

variable {i t : Index} {x : V} {r : ℝ} {F : V → ℝ} {P : Index → V → ℝ}
variable {B C : ℝ → ℝ}

def path (x : V) (i : Index) (s : ℝ) := x + s • axis i

@[simp] theorem path_zero (x : V) (i : Index) : path x i 0 = x := by simp [path]

theorem path_deriv (x : V) (i : Index) : HasDerivAt (path x i) (axis i) 0 :=
  line _ _ _

theorem path_above (p : x ∈ above t) (i : Index) :
    ∀ᶠ s in 𝓝 0, path x i s ∈ above t :=
  (path_deriv x i).continuousAt.eventually ((up_open t).eventually_mem (by simpa))

theorem path_value (h : Regular t F) (p : x ∈ above t) (i : Index) :
    HasDerivAt (fun s => F (path x i s)) (D i F x) 0 := by
  have u := (diff (h _ (show path x i 0 ∈ above t by simpa))).hasFDerivAt.comp_hasDerivAt
    0 (path_deriv x i)
  rw [path_zero] at u
  exact u

theorem path_coord (x : V) (i t : Index) :
    HasDerivAt (fun s => path x i s t) (axis i t) 0 :=
  (EuclideanSpace.proj (𝕜:=ℝ) t).hasFDerivAt.comp_hasDerivAt 0 (path_deriv x i)

theorem path_radius (p : x ∈ above t) (i : Index) :
    HasDerivAt (fun s => ‖path x i s‖) (x i / ‖x‖) 0 := by
  have u := norm_pos p
  have e := (path_deriv x i).norm_sq.sqrt (by rw [path_zero]; positivity)
  simp only [Real.sqrt_sq (norm_nonneg _),path_zero,dot_axis] at e
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  exact e

theorem path_space (x : V) (i t : Index) :
    HasDerivAt (fun s => space t (path x i s)) (2*(x i - x t * axis i t)) 0 := by
  have e := (path_deriv x i).norm_sq.sub ((path_coord x i t).pow 2)
  simpa only [path_zero,dot_axis,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_sub,mul_assoc]
    using! e

theorem path_radial {f : ℝ → ℝ} {a : ℝ} (p : x ∈ above t)
    (h : HasDerivAt f a ‖x‖) (i : Index) :
    HasDerivAt (fun s => f ‖path x i s‖) (a * (x i / ‖x‖)) 0 :=
  h.comp_of_eq 0 (path_radius p i) (by rw [path_zero])

def radial (t : Index) (F : V → ℝ) (B C : ℝ → ℝ) (x : V) :=
  (D t F (spine t ‖x‖) + deriv B ‖x‖ * space t x +
    deriv C ‖x‖ * (space t x)^2) / ‖x‖

def angular (t : Index) (B C : ℝ → ℝ) (x : V) := B ‖x‖ + 2*C ‖x‖*space t x

def outer (t : Index) (B C : ℝ → ℝ) (x : V) :=
  (deriv B ‖x‖ + 2*deriv C ‖x‖*space t x) / ‖x‖ + 4*C ‖x‖

structure Chart (t : Index) (F : V → ℝ) (P : Index → V → ℝ) (B C : ℝ → ℝ) : Prop where
  law : Balance t F P
  form : Expansion t F B C
  smooth : ∀ r, 0 < r → DifferentiableAt ℝ B r ∧ DifferentiableAt ℝ C r

namespace Chart

variable (h : Chart t F P B C)
include h

theorem partial_eq (p : x ∈ above t) (i : Index) :
    D i F x = x i * radial t F B C x + 2*(x i-x t*axis i t)*angular t B C x := by
  obtain ⟨b,c⟩ := h.smooth _ (norm_pos p)
  have a : HasDerivAt (value t F) (D t F (spine t ‖x‖)) ‖x‖ :=
    spine_deriv h.law.regular (norm_pos p)
  have j := ((path_radial p a i).add ((path_radial p b.hasDerivAt i).mul
    (path_space x i t))).add ((path_radial p c.hasDerivAt i).mul ((path_space x i t).pow 2))
  have v := (path_value h.law.regular p i).unique
    (j.congr_of_eventuallyEq ((path_above p i).mono fun s u => h.form _ u))
  rw [v,path_zero]
  unfold angular radial
  norm_num
  ring

theorem time_eq (p : x ∈ above t) : D t F x = x t * radial t F B C x := by
  rw [h.partial_eq p t,show axis t t = 1 by simp [axis]]
  ring

theorem current (p : x ∈ above t) (a : i ∈ side t) :
    P i x = -(x t/2) * x i * angular t B C x := by
  have z := h.law.rotate x p i a
  rw [h.partial_eq p i,h.time_eq p,show axis i t = 0 by simp [axis,(side_iff.mp a).symm]] at z
  linarith only [z]

theorem angular_diff (p : x ∈ above t) (a : i ∈ side t) :
    HasDerivAt (fun s => angular t B C (path x i s)) (x i * outer t B C x) 0 := by
  obtain ⟨b,c⟩ := h.smooth _ (norm_pos p)
  have u := (path_radial p b.hasDerivAt i).add
    (((path_radial p c.hasDerivAt i).const_mul 2).mul (path_space x i t))
  convert u using 1 <;> try rfl
  rw [path_zero,show axis i t = 0 by simp [axis,(side_iff.mp a).symm]]
  unfold outer
  ring

theorem divergence (p : x ∈ above t) (a : i ∈ side t) :
    D i (P i) x = -(x t/2)*(angular t B C x + (x i)^2*outer t B C x) := by
  have k := ((((path_coord x i t).div_const 2).neg.mul (path_coord x i i)).mul
    (h.angular_diff p a))
  have z := (path_value (h.law.components i) p i).unique (k.congr_of_eventuallyEq
    ((path_above p i).mono fun s u => h.current u a))
  simp only [Pi.neg_apply,Pi.mul_apply] at z
  rw [z,path_zero,show axis i t = 0 by simp [axis,(side_iff.mp a).symm],
    show axis i i = 1 by simp [axis]]
  ring

theorem identity (p : x ∈ above t) :
    2*D t F (spine t ‖x‖) - 3*‖x‖*B ‖x‖ +
      space t x * (deriv B ‖x‖ - 10*‖x‖*C ‖x‖) = 0 := by
  have s : (∑ i ∈ side t, D i (P i) x) =
      -(x t/2)*(3*angular t B C x + space t x*outer t B C x) := by
    rw [Finset.sum_congr rfl (fun i a => h.divergence p a),← Finset.mul_sum,
      Finset.sum_add_distrib,← Finset.sum_mul,← space_eq,Finset.sum_const,card_side,nsmul_eq_mul]
    norm_num
  have v := h.law.conserve x p
  rw [s,h.time_eq p] at v
  have a : 0 < x t := p
  have b := norm_pos p
  unfold angular outer radial at v
  field_simp at v
  apply mul_left_cancel₀ a.ne'
  linarith only [v]

theorem first (p : 0 < r) : B r = 2*D t F (spine t r) / (3*r) := by
  have k := h.identity (spine_above t p)
  have j : ‖spine t r‖ = r := by simp [spine,norm_smul,Real.norm_of_nonneg p.le]
  rw [space,j,spine_self] at k
  field_simp
  linarith only [k]

theorem second (p : 0 < r) : C r = deriv B r / (10*r) := by
  obtain ⟨i,a⟩ := Finset.card_pos.mp (by rw [card_side]; decide : 0 < (side t).card)
  obtain ⟨v,q,e⟩ := ray a (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  have w : r • v ∈ above t := by
    simpa only [above,mem_ofPred_eq,PiLp.smul_apply,smul_eq_mul] using
      mul_pos p (show 0 < v t from q)
  have u := h.identity w
  rw [(e _ p).1,(e _ p).2,h.first p] at u
  field_simp at u ⊢
  apply mul_left_cancel₀ (show r^2 ≠ 0 by positivity)
  linarith only [u]

theorem last (p : 0 < r) :
    C r = (D t (D t F) (spine t r) - D t F (spine t r) / r) / (15*r^2) := by
  have v := ((spine_deriv (h.law.regular.d t) p).const_mul 2).div
    ((hasDerivAt_id' r).const_mul 3) (by positivity)
  have e := v.congr_of_eventuallyEq (f₁:=B) ((lt_mem_nhds p).mono fun _ a => h.first a)
  rw [h.second p,e.deriv]
  field_simp
  ring

end Chart

/-- The two transverse coefficients are fixed by the divergence identity. -/
theorem profile_eq (a : Covariant t F) (h : Balance t F P) (p : x ∈ above t) :
    F x = value t F ‖x‖ + 2*D t F (spine t ‖x‖)/(3*‖x‖)*space t x +
      (D t (D t F) (spine t ‖x‖) - D t F (spine t ‖x‖)/‖x‖)/(15*‖x‖^2)*(space t x)^2 := by
  obtain ⟨B,C,b,c⟩ := expansion a h.regular
  have d : Chart t F P B C := ⟨h,b,c⟩
  rw [b x p,d.first (norm_pos p),d.last (norm_pos p)]

end
end Theory.WilsonLaplace.Quartic
