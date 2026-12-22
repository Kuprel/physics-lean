import math.CHSHTensor
import physics.CHSHExtract

/-!
# Factorization of the extraction on a tensor product
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {L R : Type*} [NormedAddCommGroup L] [NormedAddCommGroup R]
    [InnerProductSpace ℂ L] [InnerProductSpace ℂ R]

theorem factors {Q : L →ₗ[ℂ] R →ₗ[ℂ] H} {A B : Side H} {P : Side L} {S : Side R}
    (h : ActsOn Q A B P S) (x : L) (y : R) :
    extract A B (Q x y) = groupBits Q (swap P x) ((turn.comp (swap S)) y) := by
  apply ext <;> apply ext <;>
    simp [extract_apply,twist,collect_apply,both_apply,swap_apply,turn_apply,
      groupBits,h.az,h.ax,h.bz,h.bx] <;> module

end
end Theory.Rigidity
