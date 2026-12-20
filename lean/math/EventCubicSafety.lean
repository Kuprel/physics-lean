import math.EventInnerCubic

/-!
# A joint open test for a continuation

The step d controls the distance of the join to the original zero.
At depth 2d the polynomial is negative. Between depths zero and 2d
the strict tests imply both pressure inequalities whenever the data
at the join satisfy them.
-/
namespace Theory.EventGeometry.Spherical.Cubic
noncomputable section
open Real Set Filter Topology

abbrev Data := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def room (G : Exterior) (s f a j c t d : ℝ) : Prop :=
  2*d < s ∧ s < G.p ∧ G.A G.h - 2*a + 2*j*d + 8*c*d^2 < 0 ∧
    Safe s f a j c t

def allowed (G : Exterior) : Set Data :=
  {z | room G z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2}

theorem open_test (G : Exterior) : IsOpen (allowed G) := by
  unfold allowed room Safe
  simp only [ofPred_and,ofPred_or,value,first,second,coeffD,coeffT,densityTerm,pressureTerm,plus,minus]
  repeat' first | apply IsOpen.inter | apply IsOpen.union
  all_goals
    apply isOpen_lt
    all_goals fun_prop

theorem limit_test (G : Exterior) (d : 0 < G.D G.h) :
    ∃ c : ℝ, (G.h,G.F G.h,G.A G.h,G.J G.h,c,0,0) ∈ allowed G := by
  obtain ⟨c,h⟩ := choose_coefficient G d
  exact ⟨c,by simpa using G.hh,G.hp,by linarith only [G.rising _ le_rfl],h⟩

theorem test_limit {I : Type*} {L : Filter I} {G : Exterior} {c₀ : ℝ}
    (v : (G.h,G.F G.h,G.A G.h,G.J G.h,c₀,0,0) ∈ allowed G)
    {s f a j c t d : I → ℝ} (hs : Tendsto s L (𝓝 G.h)) (hf : Tendsto f L (𝓝 (G.F G.h)))
    (ha : Tendsto a L (𝓝 (G.A G.h))) (hj : Tendsto j L (𝓝 (G.J G.h)))
    (hc : Tendsto c L (𝓝 c₀)) (ht : Tendsto t L (𝓝 0)) (hd : Tendsto d L (𝓝 0)) :
    ∀ᶠ i in L, room G (s i) (f i) (a i) (j i) (c i) (t i) (d i) := by
  have k := hs.prodMk_nhds (hf.prodMk_nhds (ha.prodMk_nhds
    (hj.prodMk_nhds (hc.prodMk_nhds (ht.prodMk_nhds hd)))))
  exact k.eventually ((open_test G).eventually_mem v)

end
end Theory.EventGeometry.Spherical.Cubic
