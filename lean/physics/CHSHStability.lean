import physics.CHSHExtract

/-!
# Two stabilizer bounds from the CHSH deficit
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A B : Side H} {v : H} {δ : ℝ}

theorem action_errors (h : Separated A B) (hv : ‖v‖ = 1)
    (hq : 2*√2 - score A B v ≤ δ) :
    ‖extract A B (A.X v) - left.X (extract A B v)‖ ≤ 6 * error δ ∧
    ‖extract A B (B.X v) - right.X (extract A B v)‖ ≤ 6 * error δ :=
  ⟨(first_x _ _ _).trans (anticommutator h hv hq),
   (second_x h _).trans (anticommutator h.symm hv (by rwa [score_swap]))⟩

theorem stabilizers (h : Separated A B) (hv : ‖v‖ = 1)
    (hq : 2*√2 - score A B v ≤ δ) :
    ‖zGate (extract A B v) + both zGate (extract A B v)‖ ≤ 7 * error δ ∧
    ‖xGate (extract A B v) + both xGate (extract A B v)‖ ≤ 13 * error δ := by
  let w := extract A B v
  let e := extract A B (A.X v) - left.X w
  let d := extract A B (B.X v) - right.X w
  obtain ⟨hez,hex⟩ := residuals hv hq
  have he : ‖e‖ ≤ 6 * error δ := (action_errors h hv hq).1
  have hd : ‖c • d‖ ≤ 6 * error δ := by
    rw [norm_smul,c_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) r_le).trans (action_errors h hv hq).2
  constructor
  · have z : zGate w + both zGate w = extract A B (A.Z v - plus B v) + c • d := by
      have k := effective_z w
      rw [plus_apply] at k
      rw [map_sub,plus_apply,map_smul,map_add,first_z,second_z h]
      change zGate w + both zGate w =
        zGate w - c • (right.Z w + extract A B (B.X v)) +
          c • (extract A B (B.X v) - right.X w)
      linear_combination (norm := module) k
    rw [z]
    apply (norm_add_le _ _).trans
    rw [LinearIsometry.norm_map]
    linarith only [hez,hd]
  · have x : xGate w + both xGate w = extract A B (A.X v - minus B v) - e - c • d := by
      have k := effective_x w
      rw [minus_apply] at k
      rw [map_sub,minus_apply,map_smul,map_sub,second_z h]
      change xGate w + both xGate w =
        extract A B (A.X v) - c • (right.Z w - extract A B (B.X v)) -
          (extract A B (A.X v) - xGate w) - c • (extract A B (B.X v) - right.X w)
      linear_combination (norm := module) k
    rw [x]
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_sub_le _ _) _).trans
    rw [LinearIsometry.norm_map]
    linarith only [hex,he,hd]


end
end Theory.Rigidity
