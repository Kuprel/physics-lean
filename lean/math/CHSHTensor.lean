import math.CHSHExtract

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

/-- The two qubit registers are collected in front of the original factors. -/
def groupBits (Q : L →ₗ[ℂ] R →ₗ[ℂ] H) (x : Bit L) (y : Bit R) : Bits H :=
  pair (pair (Q x.fst y.fst) (Q x.fst y.snd)) (pair (Q x.snd y.fst) (Q x.snd y.snd))

/-- The four intertwining laws for operators acting on their respective tensor factors.
The pairing can include additional identity factors. -/
structure ActsOn (Q : L →ₗ[ℂ] R →ₗ[ℂ] H) (A B : Side H) (P : Side L) (S : Side R) : Prop where
  az : ∀ x y, A.Z (Q x y) = Q (P.Z x) y
  ax : ∀ x y, A.X (Q x y) = Q (P.X x) y
  bz : ∀ x y, B.Z (Q x y) = Q x (S.Z y)
  bx : ∀ x y, B.X (Q x y) = Q x (S.X y)

theorem factors {Q : L →ₗ[ℂ] R →ₗ[ℂ] H} {A B : Side H} {P : Side L} {S : Side R}
    (h : ActsOn Q A B P S) (x : L) (y : R) :
    extract A B (Q x y) = groupBits Q (swap P x) ((turn.comp (swap S)) y) := by
  apply ext <;> apply ext <;>
    simp [extract_apply,twist,collect_apply,both_apply,swap_apply,turn_apply,
      groupBits,h.az,h.ax,h.bz,h.bx] <;> module


end
end Theory.Rigidity
