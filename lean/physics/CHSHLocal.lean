import math.CHSHLocal
import physics.CHSHQubit

/-!
# Two independent extractions on commuting sides
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Each side adds just one qubit, using its own two reflections. -/
def collect (A B : Side H) : H →ₗᵢ[ℂ] Bits H := (both (swap B)).comp (swap A)

theorem collect_apply (A B : Side H) (v : H) :
    collect A B v = both (swap B) (swap A v) := rfl

variable {A B : Side H} {v : H}

theorem interchange (h : Separated A B) (v : H) :
    collect A B v = exchange (collect B A v) := by
  apply ext <;> apply ext <;>
    simp only [collect_apply,exchange_apply,both_apply,swap_apply,fst_pair,snd_pair,
      map_add,map_sub,map_smul,h.zz,h.zx,h.xz,h.xx,fst_smul,snd_smul,fst_add,snd_add,fst_sub,snd_sub] <;> module

theorem alice_z (A B : Side H) (v : H) :
    collect A B (A.Z v) = zGate (collect A B v) := by
  simp [collect_apply,swap_z,both_apply,z_apply]

theorem alice_x (A B : Side H) (v : H) :
    ‖collect A B (A.X v) - xGate (collect A B v)‖ ≤ ‖anti A v‖ := by
  change ‖both (swap B) (swap A (A.X v)) - both (swap B) (xGate (swap A v))‖ ≤ _
  rw [← map_sub,LinearIsometry.norm_map]
  exact swap_x A v

theorem bob_z (h : Separated A B) (v : H) :
    collect A B (B.Z v) = both zGate (collect A B v) := by
  rw [interchange h,alice_z,interchange h]
  rfl

theorem bob_x (h : Separated A B) (v : H) :
    ‖collect A B (B.X v) - both xGate (collect A B v)‖ ≤ ‖anti B v‖ := by
  rw [interchange h,interchange h]
  change ‖exchange (collect B A (B.X v)) - exchange (xGate (collect B A v))‖ ≤ _
  rw [← map_sub,LinearIsometry.norm_map]
  exact alice_x B A v

end
end Theory.Rigidity
