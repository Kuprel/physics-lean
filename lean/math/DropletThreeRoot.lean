import math.DropletThreeWeights

/-!
# A positive solution of the three-point interpolation equation

A continuous expression changes sign before z reaches one. A root
cannot be supported at only one endpoint.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


open Set Filter Topology
variable {X Y k : ℝ} {p r q : ℕ}

theorem two_weights (u : 0 < X) (h : X < Y) (l : 0 < k)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) :
    ∃ z a b : ℝ, 0 < z ∧ z < 1 ∧ 0 < a ∧ 0 < b ∧ balance X Y (z^p) (z^q) a b = 0 ∧
      (1-z^r)*(b+z^p*a) = k*(1-z^p)*(z^r*b+a) := by
  let A (z : ℝ) := firstWeight k (z^p) (z^r)
  let B (z : ℝ) := lastWeight k (z^p) (z^r)
  let F (z : ℝ) := balance X Y (z^p) (z^q) (A z) (B z)
  have c : Continuous F := by unfold F A B balance firstWeight lastWeight; fun_prop
  have w : 0 < F 0 := by
    simp only [F,balance,A,B,firstWeight,lastWeight,zero_pow d.ne',zero_pow e.ne',
      zero_pow f.ne',sub_zero,mul_one,mul_zero,zero_mul,add_zero,zero_add,
      max_eq_left l.le,max_eq_left zero_le_one]
    positivity
  have m : Tendsto (fun z : ℝ => Y*z^q) (𝓝[<] 1) (𝓝 Y) := by
    have h₁ : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_pow,mul_one] using (h₁.pow q).const_mul Y
  obtain ⟨t,i,j,v⟩ := ((m.eventually (Ioi_mem_nhds h)).and
    (((show Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds zero_lt_one)).and self_mem_nhdsWithin)).exists
  have endpt : F t < 0 := balance_neg u (pow_pos j _) (pow_pos j _)
    (pow_le_one₀ j.le (le_of_lt v)) i (le_max_right _ _) (le_max_right _ _)
    (weights_pos l (pow_lt_one₀ j.le v d.ne') (pow_lt_one₀ j.le v e.ne'))
  obtain ⟨z,a,b⟩ := intermediate_value_Icc' j.le c.continuousOn
    (show (0:ℝ) ∈ Icc (F t) (F 0) from ⟨endpt.le,w.le⟩)
  have y := a.2.trans_lt (show t < 1 from v)
  have x : 0 < z := a.1.lt_of_ne fun z0 => by subst z; exact w.ne b.symm
  have k' := full_weights (pow_pos x p) (pow_pos x q) h (le_max_right _ _) (le_max_right _ _)
    (weights_pos l (pow_lt_one₀ x.le y d.ne') (pow_lt_one₀ x.le y e.ne')) b
  refine ⟨z,A z,B z,x,y,k'.1,k'.2,b,?_⟩
  obtain ⟨g,g'⟩ := k'
  simp only [lt_max_iff,lt_self_iff_false,or_false] at g g'
  unfold A B firstWeight lastWeight
  rw [max_eq_left g.le,max_eq_left g'.le]
  ring

end
end Theory.Droplet.MomentFit
