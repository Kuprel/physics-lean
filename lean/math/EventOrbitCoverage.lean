import math.EventEnvelopeLimit

/-!
# Existence of a survey and two explicit exteriors

A usable record can be taken at a different positive, unknown time at
each orbit. Both a vacuum profile and a different strictly concave
profile meet the hypotheses.
-/

namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real Orbital Filter Topology Matrix JacobiEvolution.Coupled

theorem Exterior.survey (G : Exterior) :
    ∃ (P : Ioi G.p → Snapshot) (f : Fits P G), f.Dense ∧
      (∀ i, f.x i = i.val) ∧
      ∀ i : Ioi G.p, ∃ t > 0, Seen (P i) (G.site i.val i.property) t := by
  have o : (1 : Mat)* (1 : Mat)ᵀ = 1 := by simp
  let S (i : Ioi G.p) := G.site i.val i.property
  have k (i : Ioi G.p) : ∃ t > 0, Full.Good (Full.sample ((S i).experiment 1) t) := by
    have v := ((S i).usable 1 o).filter_mono (nhdsGT_le_nhdsNE _)
    exact (eventually_mem_nhdsWithin.and v).exists
  choose t a b using k
  let P (i : Ioi G.p) := Full.sample ((S i).experiment 1) (t i)
  have d (i : Ioi G.p) : Seen (P i) (S i) (t i) := ⟨_,o,rfl⟩
  let f : Fits P G := ⟨Subtype.val,fun i => i.property,b,fun i => ⟨_,d i⟩⟩
  refine ⟨P,f,?_,fun _ => rfl,fun i => ⟨t i,a i,d i⟩⟩
  intro l u h w
  obtain ⟨x,c,e⟩ := exists_between w
  exact ⟨⟨x,h.trans_lt c⟩,c,e⟩

/-- In units with squared inner radius one. -/
def inverseSquare : Exterior where
  h := 1
  p := 2
  F x := 1 - 1/x
  A x := 1/x^2
  J x := -2/x^3
  hh := one_pos
  hp := by norm_num
  horizon := by norm_num
  photon := by norm_num
  first x hx := by
    have a := one_pos.trans_le hx
    apply (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) a.ne').const_sub 1).congr_deriv
    ring
  second x hx := by
    have a := one_pos.trans_le hx
    apply ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).pow 2) (sq_pos_of_pos a).ne').congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring
  rising x hx := by have := one_pos.trans_le hx; positivity
  falling x hx := div_neg_of_neg_of_pos (by norm_num) (pow_pos (one_pos.trans_le hx) _)
  bounded x hx := sub_le_self _ (by have := one_pos.trans_le hx; positivity)

/-- A mass-one Schwarzschild exterior. -/
def vacuum : Exterior where
  h := 4
  p := 9
  F x := 1 - 2/√x
  A x := 1/(x*√x)
  J x := -3/(2*x^2*√x)
  hh := by norm_num
  hp := by norm_num
  horizon := by norm_num
  photon := by norm_num
  first x hx := by
    have a : 0 < x := by linarith
    have k := sqrt_pos.mpr a
    apply (((hasDerivAt_const x (2:ℝ)).div ((hasDerivAt_id' x).sqrt a.ne') k.ne').const_sub 1).congr_deriv
    field_simp
    nlinarith [sq_sqrt a.le]
  second x hx := by
    have a : 0 < x := by linarith
    have k := sqrt_pos.mpr a
    apply ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sqrt a.ne'))
      (mul_pos a k).ne').congr_deriv
    simp only [Pi.mul_apply]
    field_simp
    nlinarith [sq_sqrt a.le]
  rising x hx := by
    have a : 0 < x := by linarith
    positivity
  falling x hx := by
    have a : 0 < x := by linarith
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  bounded x _ := sub_le_self _ (by positivity)

end
end Theory.EventGeometry.Spherical
