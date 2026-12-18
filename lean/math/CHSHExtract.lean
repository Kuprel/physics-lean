import math.CHSHRotation

/-!
# The extraction and its four effective measurements
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def twist : Bits H →ₗᵢ[ℂ] Bits H := both turn

theorem twist_twist (u : Bits H) : twist (twist u) = u := by
  apply ext <;> simp [twist,both_apply,turn_turn]

def left : Side (Bits H) where
  Z := zGate
  X := xGate
  zz u := by apply ext <;> simp [z_apply]
  xx _ := rfl

def right : Side (Bits H) where
  Z := twist.comp ((both zGate).comp twist)
  X := twist.comp ((both xGate).comp twist)
  zz u := by
    change twist (both zGate (twist (twist (both zGate (twist u))))) = u
    rw [twist_twist,show ∀ x : Bits H, both zGate (both zGate x) = x by
      intro x; apply ext <;> apply ext <;> simp [both_apply,z_apply],twist_twist]
  xx u := by
    change twist (both xGate (twist (twist (both xGate (twist u))))) = u
    rw [twist_twist,show ∀ x : Bits H, both xGate (both xGate x) = x from fun _ => rfl,
      twist_twist]

theorem right_z (u : Bits H) :
    right.Z u = -(c • (both zGate u + both xGate u)) := by
  have e (v : Bit H) : turn (zGate (turn v)) = -(c • (zGate v + xGate v)) := by
    rw [turn_z,turn_turn]
  change twist (both zGate (twist u)) = _
  apply ext <;> simp [twist,both_apply,e]

theorem right_x (u : Bits H) :
    right.X u = -(c • (both zGate u - both xGate u)) := by
  have e (v : Bit H) : turn (xGate (turn v)) = -(c • (zGate v - xGate v)) := by
    rw [turn_x,turn_turn]
  change twist (both xGate (twist u)) = _
  apply ext <;> simp [twist,both_apply,e]

theorem effective_z (u : Bits H) : plus right u = -both zGate u := by
  rw [plus_apply,right_z,right_x]
  match_scalars <;> first | ring1 | linear_combination -2 * c_sq

theorem effective_x (u : Bits H) : minus right u = -both xGate u := by
  rw [minus_apply,right_z,right_x]
  match_scalars <;> first | ring1 | linear_combination -2 * c_sq

def extract (A B : Side H) : H →ₗᵢ[ℂ] Bits H :=
  twist.comp (collect A B)

theorem extract_apply (A B : Side H) (v : H) : extract A B v = twist (collect A B v) := rfl

variable {A B : Side H} {v : H}

theorem first_z (A B : Side H) (v : H) :
    extract A B (A.Z v) = left.Z (extract A B v) := by
  simp [extract_apply,alice_z,left,twist,both_apply,z_apply]

theorem first_x (A B : Side H) (v : H) :
    ‖extract A B (A.X v) - left.X (extract A B v)‖ ≤ ‖anti A v‖ := by
  change ‖twist (collect A B (A.X v)) - twist (xGate (collect A B v))‖ ≤ _
  rw [← map_sub,LinearIsometry.norm_map]
  exact alice_x A B v

theorem second_z (h : Separated A B) (v : H) :
    extract A B (B.Z v) = right.Z (extract A B v) := by
  change twist (collect A B (B.Z v)) = twist (both zGate (twist (twist (collect A B v))))
  rw [twist_twist,bob_z h]

theorem second_x (h : Separated A B) (v : H) :
    ‖extract A B (B.X v) - right.X (extract A B v)‖ ≤ ‖anti B v‖ := by
  change ‖twist (collect A B (B.X v)) - twist (both xGate (twist (twist (collect A B v))))‖ ≤ _
  rw [twist_twist,← map_sub,LinearIsometry.norm_map]
  exact bob_x h v

end
end Theory.Rigidity
