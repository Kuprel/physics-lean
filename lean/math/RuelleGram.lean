import math.RuelleCook
import math.WickWords

/-!
# Haag–Ruelle scalar products

Commute one annihilator through the right word. The scalar term in each
commutator is fixed on the vacuum, and moving its remainder through the
other factors costs a rapidly decreasing error. The left and right
velocity supports need only be disjoint within each word.
-/
namespace Theory.Ruelle.Packets
open Filter ContinuousLinearMap
open scoped InnerProductSpace Topology
noncomputable section

variable {I K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] (P : Packets I H) (Ω : H) (v : I → K)

structure VacuumLaw : Prop where
  unit : ‖Ω‖ = 1
  fixed : P.Stationary Ω
  kills : ∀ i t, adjoint (P.create i t) Ω = 0
  pair : ∀ i j t, adjoint (P.create i t) (P.create j t Ω) = ⟪v i, v j⟫_ℂ • Ω

def contraction (i : I) (l : List I) (t : ℝ) :=
  pick (fun j => ⟪v i, v j⟫_ℂ) (fun w => P.state Ω w t) l

theorem next_contraction (i j : I) (l : List I) (t : ℝ) :
    P.contraction Ω v i (j::l) t =
      ⟪v i, v j⟫_ℂ • P.state Ω l t + P.create j t (P.contraction Ω v i l t) := by
  unfold contraction
  rw [pick, map_pick]
  rfl

theorem annihilate (h : P.VacuumLaw Ω v) (i : I) {l : List I} (hl : l.Pairwise P.disjoint) :
    Rapid (fun t => adjoint (P.create i t) (P.state Ω l t) - P.contraction Ω v i l t) := by
  induction l with
  | nil => simpa [state, h.kills, contraction, pick] using (Rapid.zero (E := H))
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.pairwise_cons.mp hl
    have hp := P.through Ω (fun t => bracket (adjoint (P.create i t)) (P.create j t))
      ⟪v i, v j⟫_ℂ (fun t => by simp [bracket, mul_apply_eq_comp, h.kills, h.pair])
      l (fun k hk => P.double i (hj k hk))
    apply (hp.add ((P.growth j).act_rapid (ih hl))).congr
    filter_upwards with t
    rw [P.next_contraction, state]
    simp only [bracket, sub_apply, mul_apply_eq_comp, map_sub]
    abel

theorem finite_gram (h : P.VacuumLaw Ω v) (l : List I) {r : List I} (hr : r.Pairwise P.disjoint) :
    Tendsto (fun t => ⟪P.state Ω l t, P.state Ω r t⟫_ℂ) atTop (𝓝 (wick v l r)) := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil =>
      simp [wick, state, inner_self_eq_norm_sq_to_K, h.unit]
    | cons j r =>
      simp only [state, ← adjoint_inner_left, h.kills, inner_zero_left, wick, List.cons_ne_nil,
        ite_false]
      exact tendsto_const_nhds
  | cons i l ih =>
    have hw := tendsto_pick (fun j => ⟪v i, v j⟫_ℂ)
      (fun t w => ⟪P.state Ω l t, P.state Ω w t⟫_ℂ) (wick v l) r
      (fun w hw => ih (hr.sublist hw))
    have he : Rapid (fun t => ⟪P.state Ω l t,
        adjoint (P.create i t) (P.state Ω r t) - P.contraction Ω v i r t⟫_ℂ) :=
      (P.tame Ω l).productRapid (P.annihilate Ω v h i hr) (fun _ => norm_inner_le_norm _ _)
    have ha := he.vanish.add hw
    rw [zero_add] at ha
    apply ha.congr'
    filter_upwards with t
    have hc := map_pick (innerSL ℂ (P.state Ω l t)) (fun j => ⟪v i, v j⟫_ℂ)
      (fun w => P.state Ω w t) r
    simp only [innerSL_apply_apply] at hc
    rw [inner_sub_right, contraction, hc, sub_add_cancel, adjoint_inner_right, state]

theorem gram (h : P.VacuumLaw Ω v) {l r : List I}
    (hl : l.Pairwise P.disjoint) (hr : r.Pairwise P.disjoint) :
    ⟪P.limit Ω l, P.limit Ω r⟫_ℂ = wick v l r :=
  tendsto_nhds_unique ((P.scattering_limit Ω h.fixed hl).inner (𝕜 := ℂ)
    (P.scattering_limit Ω h.fixed hr)) (P.finite_gram Ω v h l hr)

end
end Theory.Ruelle.Packets
