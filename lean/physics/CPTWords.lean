import math.CPTWords
import physics.CPTBoundary

/-! # Antiunitary CPT on Wightman field words -/
namespace Theory.CPT
open CyclicIsometry
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {A : Type*}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Wightman
variable {F : Fields A} (W : Wightman F H)

omit [CompleteSpace H] in
theorem gram_image (u v : Word A) : ⟪W.image u,W.image v⟫_ℂ = ⟪W.ket v,W.ket u⟫_ℂ := by
  rw [image,image,inner_smul_left,inner_smul_right,W.gram,W.gram,F.exchange,W.boundary.cpt]
  change _ * (_ * (F.scale _ * _)) = _
  rw [F.scale_append,F.scale_dagger]
  calc
    _ = (conj (F.scale u)*F.scale u) * (conj (F.scale v)*F.scale v) *
        W.M (F.dagger v ++ u) := by ring
    _ = _ := by rw [F.scale_unit,F.scale_unit,one_mul,one_mul]

/-- CPT on all states, uniquely determined by the dense word domain. -/
theorem cpt :
    ∃! T : Antiunitary H, ∀ w, T (W.ket w) = W.image w := by
  obtain ⟨T,h⟩ := Antiunitary.extension W.ket W.image W.cyclic W.total_image W.gram_image
  refine ⟨T,h,?_⟩
  intro S k
  have eq := S.determine W.cyclic T (fun w => (k w).trans (h w).symm)
  cases S
  cases T
  exact congrArg (fun f => f) (by congr 1; exact funext eq)

def theta := W.cpt.exists.choose

theorem on_words (w : Word A) : W.theta (W.ket w) = W.image w := W.cpt.exists.choose_spec w

theorem fixes_vacuum : W.theta (W.ket []) = W.ket [] := by
  simp [on_words,image,Fields.scale,Fields.mirror,wordPhase,phase]

end Wightman
end
end Theory.CPT
