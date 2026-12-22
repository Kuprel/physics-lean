import math.CPTBoundary
import math.AntiExtension

/-! # Antiunitary CPT on Wightman field words -/
namespace Theory.CPT
open CyclicIsometry
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {A : Type*}

namespace Fields
variable (F : Fields A)

def adj (p : Letter A) : Letter A := (F.bar p.1,p.2)
def dagger (w : Word A) := (w.map F.adj).reverse
def mirror (w : Word A) := w.map (fun p => F.adj (reflect p))
def scale := wordPhase F.spin

theorem twice (w : Word A) : F.mirror (F.mirror w) = w := by
  have h (p : Letter A) : F.adj (reflect (F.adj (reflect p))) = p := by
    apply Prod.ext
    · exact F.invol _
    · exact Subtype.ext (funext fun x => congrArg p.2.val (neg_neg x))
  simp [mirror,Function.comp_def,h]

theorem exchange (u v : Word A) :
    F.dagger (F.mirror u) ++ F.mirror v = reflected (F.dagger v ++ u) := by
  have e (p : Letter A) : F.adj (F.adj (reflect p)) = reflect p :=
    Prod.ext (F.invol _) rfl
  have d (p : Letter A) : reflect (F.adj p) = F.adj (reflect p) := rfl
  simp [dagger,mirror,reflected,Function.comp_def,e,d]

theorem scale_append (u v : Word A) :
    F.scale (u ++ v) = F.scale u * F.scale v := by simp [scale,wordPhase,phase]

theorem scale_dagger (w : Word A) : F.scale (F.dagger w) = conj (F.scale w) := by
  simp only [scale,wordPhase,phase,dagger,List.map_reverse,product_reverse]
  induction w with
  | nil => simp
  | cons p w h =>
    rw [List.map_cons,List.map_cons,product_cons,h,List.map_cons,product_cons,map_mul]
    simp only [adj,F.dual,Spin.conjugate]

theorem scale_unit (w : Word A) : conj (F.scale w) * F.scale w = 1 :=
  unit_phase _ _

end Fields

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The cyclic family of smeared field words, with the vacuum at the
empty word and the usual adjoint and boundary-value axioms. -/
structure Wightman (F : Fields A) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  K : Kernel A
  M : Word A → ℂ
  boundary : Boundary F.spin K M
  ket : Word A → H
  cyclic : Total ket
  gram : ∀ u v, ⟪ket u,ket v⟫_ℂ = M (F.dagger u ++ v)
  vacuum : ‖ket []‖ = 1

namespace Wightman
variable {F : Fields A} (W : Wightman F H)

def image (w : Word A) := F.scale w • W.ket (F.mirror w)

omit [CompleteSpace H] in
theorem total_image : Total W.image := by
  intro x h
  apply W.cyclic x
  intro w
  have z := h (F.mirror w)
  rw [image,F.twice,inner_smul_left] at z
  exact (mul_eq_zero.mp z).resolve_left (left_ne_zero_of_mul_eq_one (F.scale_unit _))

end Wightman
end
end Theory.CPT
