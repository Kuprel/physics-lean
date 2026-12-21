import CheckFirstZero

/-!
# A sufficient test on six axial energy readings

Each radius uses three axial values at the corresponding Euclidean
distances. The constant part cancels separately in each triple. A
weighted drop within the square-root search region forces a negative
spatial response in that same region.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {n : ℕ} {x y D : ℝ}

def axialTriple (n : ℕ) (s : ℝ) :=
  let t := stamp n
  M.energyPair (radius t s) - 2*M.energyPair (radius (t+1) s) + M.energyPair (radius (t+2) s)

theorem axialTriple_eq (n : ℕ) (s : ℝ) :
    M.axialTriple n s = Data.delta M.radialData.field (stamp n) s := by
  have p := stamp_pos n
  simp only [axialTriple,Data.delta,change,Data.field]
  rw [M.radial_excess (radius_pos p s),M.radial_excess (radius_pos (by positivity) s),
    M.radial_excess (radius_pos (by positivity) s)]
  unfold excess
  ring

theorem drop_negative {i : Axis} (a : i ∈ side timeAxis) (p : 0 < x) (q : x < y)
    (h : y^5*M.axialTriple n y < x^5*M.axialTriple n x) :
    ∃ s ∈ Ioo 0 y, M.offAxis i n s < 0 := by
  rw [M.axialTriple_eq,M.axialTriple_eq] at h
  obtain ⟨s,b,v⟩ := M.radialData.sign_of_mass_drop (stamp_pos n) p q (K:=0)
    (by simpa only [add_zero] using h)
  have j (r : ℝ) (e : 0 < r) := Quartic.radial_response M.data.density_balance
    M.data.density_positive M.data.density_anti M.density_limit (fun _ u => M.density_above u)
    M.covariant_density a e s
  have u := stamp_pos n
  refine ⟨s,b,?_⟩
  rw [offAxis,Quartic.increment_point _ _ _ _ _ M.plateau,
    j _ u,j _ (by positivity),j _ (by positivity)]
  rw [neg_zero] at v
  exact v

def RadialDrop (D : ℝ) (n : ℕ) :=
  ∃ x y : ℝ, 0 < x ∧ x < y ∧ y^2 ≤ D*stamp n ∧
    y^5*M.axialTriple n y < x^5*M.axialTriple n x

theorem crossing_of_drop (h : M.RadialDrop D n) :
    ∀ᶠ b in latticeLimit, M.Crosses D (n,b) := by
  obtain ⟨x,y,p,q,d,k⟩ := h
  obtain ⟨i,a⟩ := Finset.card_pos.mp (by rw [card_side]; decide : 0 < (side timeAxis).card)
  obtain ⟨s,v,r⟩ := M.drop_negative a p q k
  have u : Tendsto (fun b => M.lateral b n i s) latticeLimit (𝓝 (M.offAxis i n s)) := by
    simp only [lateral,dif_pos a]
    exact M.response_limit n _
  filter_upwards [u.eventually (gt_mem_nhds r)] with b e
  change M.lateral b n i s < 0 at e
  rw [lateral,dif_pos a] at e
  refine ⟨_,_,?_,e.le⟩
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,sq_abs,div_le_iff₀ (stamp_pos _)]
  exact (pow_le_pow_left₀ v.1.le v.2.le 2).trans d

theorem drops_cross (h : ∃ᶠ n in atTop, M.RadialDrop D n) :
    ∃ᶠ x in lateBoxes, M.Crosses D x := by
  intro v
  obtain ⟨n,d,q⟩ := (h.and_eventually (eventually_curry_iff.mp v)).exists
  obtain ⟨b,p,k⟩ := ((M.crossing_of_drop d).and q).exists
  exact k p

theorem gap_of_radial_drop (h : ∃ᶠ n in atTop, M.RadialDrop D n) :
    let Δ := lowerRoot/D/8000000
    0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) :=
  M.gap_of_crossing (M.drops_cross h)

end MatchedModel

theorem matched_of_radial_drop
    (h : ∀ G, ∃ M : MatchedModel G, ∃ D : ℝ, ∃ᶠ n in atTop, M.RadialDrop D n) :
    MatchedGap := by
  apply matched_of_crossing
  intro G
  obtain ⟨M,D,k⟩ := h G
  exact ⟨M,D,M.drops_cross k⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.axialTriple_eq
#print axioms WilsonPublicCheck.MatchedModel.drop_negative
#print axioms WilsonPublicCheck.MatchedModel.crossing_of_drop
#print axioms WilsonPublicCheck.MatchedModel.gap_of_radial_drop
#print axioms WilsonPublicCheck.matched_of_radial_drop
