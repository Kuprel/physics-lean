import physics.StaticPowers
import math.StaticBounds

/-!
# Which static clauses follow from a measured tail?

A positive inverse power with a nonzero leading coefficient decays
and has a power lower bound. The sign and response to a screen are
separate. Four examples vary the clauses individually while fixing
the pair, charge, radii and set of admissible designs.
-/
namespace Theory.ExperimentalConditions
open Filter Topology StaticExperiments PowerTails
variable {P S : Type*} {T : StaticTest P S}

theorem static_of_leading_term {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : a ≠ 0)
    (lim : Tendsto (fun r : ℝ => r ^ k * T.bare T.pair r) atTop (𝓝 a)) :
    E2 T ∧ E3 T := by
  obtain ⟨R,hR,bound⟩ := lower_bound_of_limit ha lim
  exact ⟨decay_of_limit hk lim,k,hk,|a|/2,half_pos (abs_pos.mpr ha),R,hR,bound⟩

theorem E4.iff_ratio :
    E4 T ↔ ∃ η : ℝ, 0 < η ∧ ∀ b, ∀ r > clearance T, T.admissible T.pair b r →
      T.bare T.pair r ≠ 0 → η ≤ T.screened T.pair b r / T.bare T.pair r := by
  unfold E4
  simp only [transmission]

theorem E4.transparent
    (pass : ∀ b, ∀ r > clearance T, T.admissible T.pair b r →
      T.screened T.pair b r = T.bare T.pair r) : E4 T := by
  refine ⟨1,one_pos, fun b r hr ok => ?_⟩
  rw [pass b r hr ok, one_mul, sq]

end Theory.ExperimentalConditions

namespace Theory.StaticExperiments
open Filter Topology ExperimentalConditions
noncomputable section

theorem sign_independent :
    ∃ T : StaticTest Unit Unit, ¬ E1 T ∧ E2 T ∧ E3 T ∧ E4 T := by
  let T := response (fun r => -r⁻¹) (fun r => -r⁻¹)
  have lim : Tendsto (fun r : ℝ => r^1 * T.bare T.pair r) atTop (𝓝 (-1)) := by
    simpa [T,response] using (PowerTails.inverse_power 1).neg
  obtain ⟨h24,h25⟩ := static_of_leading_term (T := T) (k := 1) one_pos
    (show (-1 : ℝ) ≠ 0 by norm_num) lim
  refine ⟨T,?_,h24,h25,E4.transparent (fun _ _ _ _ => rfl)⟩
  intro h
  have hn := h 3 (by norm_num [T,clearance,response,inversePower])
  norm_num [T,response] at hn

theorem decay_independent :
    ∃ T : StaticTest Unit Unit, E1 T ∧ ¬ E2 T ∧ E3 T ∧ E4 T := by
  let T := response (fun _ => 1) (fun _ => 1)
  refine ⟨T,fun _ _ => zero_le_one,?_,⟨1,one_pos,1,one_pos,1,one_pos,?_⟩,
    E4.transparent (fun _ _ _ _ => rfl)⟩
  · intro h
    have c : Tendsto (T.bare T.pair) atTop (𝓝 1) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique c h)
  · intro r hr
    simpa [T,response] using hr.le

theorem lower_bound_independent :
    ∃ T : StaticTest Unit Unit, E1 T ∧ E2 T ∧ ¬ E3 T ∧ E4 T := by
  let T := response (fun _ => 0) (fun _ => 0)
  refine ⟨T,fun _ _ => le_rfl,tendsto_const_nhds,?_,
    E4.transparent (fun _ _ _ _ => rfl)⟩
  rintro ⟨n,_,c,hc,R,_,b⟩
  have := b (R+1) (lt_add_one R)
  exact hc.not_ge (by simpa [T,response] using this)

theorem transmission_independent :
    ∃ T : StaticTest Unit Unit, E1 T ∧ E2 T ∧ E3 T ∧ ¬ E4 T := by
  let T := response (fun r => r⁻¹ ^ 1) (fun _ => 0)
  obtain ⟨a,b,c,_⟩ := inversePower_facts (k := 1) one_pos
  refine ⟨T,a,b,c,?_⟩
  rintro ⟨η,hη,h⟩
  have e := h () 3 (by norm_num [T,clearance,response,inversePower]) trivial
  change η * ((3:ℝ)⁻¹ ^ 1)^2 ≤ (3:ℝ)⁻¹ ^ 1 * 0 at e
  rw [mul_zero] at e
  exact (show 0 < η * ((3:ℝ)⁻¹ ^ 1)^2 by positivity).not_ge e

end
end Theory.StaticExperiments
