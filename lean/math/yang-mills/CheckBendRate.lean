import CheckFluxDrop
import math.WilsonBendRate

/-!
# The decay rate of the axial second derivative

Positivity for the differentiated insertion gives monotonicity of the
logarithmic decay. Comparing a common mean value point with both ends
of each sampling interval identifies the limit.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open WilsonForms WilsonForms.Combo WilsonJet

namespace Width
variable {i : Index} {F : V → ℝ}

theorem clock_positive (a : PositiveTime i F) (h : Regular i F) :
    PositiveTime i (D i (D i F)) := by
  have p : Positive (kernel (above i) (mirror i) (fun _ _ : Unit => F)) :=
    a.pull (fun x : Unit × above i => atom x.2)
  have z := (lift_positive (up_open i) above_add (fun _ _ => h) p).pull
    (fun x : above i => atom (((),some (axis i)),x))
  simpa only [atom_pair,kernel,lifted,Option.map_some,mirror_axis,op] using! z

end Width

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {n : ℕ} {t D : ℝ}

def bendRate := M.radialData.curvatureRate

theorem bendRate_pos (p : 0 < t) : 0 < M.bendRate t :=
  M.radialData.curvatureRate_pos (M.second_strict _ p) p

theorem bendRate_floor (p : 0 < t) : 7 ≤ t*M.bendRate t :=
  M.radialData.rate_floor (M.second_strict _ p) p

theorem bendRate_anti : AntitoneOn M.bendRate (Ioi 0) := by
  let F := D timeAxis (D timeAxis M.data.density)
  have a : PositiveTime timeAxis F :=
    Width.clock_positive M.data.density_positive M.data.density_balance.regular
  have h : Regular timeAxis F := (M.data.density_balance.regular.d timeAxis).d timeAxis
  have e (u : ℝ) (p : 0 < u) : M.radialData.second u = F (spine timeAxis u) :=
    second_system M.data.density_balance M.data.density_positive M.data.density_anti
      M.density_limit (fun _ r => M.density_above r) p
  have j := Width.slope_falls h a
    (fun u p => (M.second_strict u p).trans_eq (e u p))
  have b (u : ℝ) (p : 0 < u) :
      M.bendRate u = -D timeAxis F (spine timeAxis u) / F (spine timeAxis u) := by
    have d : M.radialData.second =ᶠ[𝓝 u] fun z => F (spine timeAxis z) :=
      (lt_mem_nhds p).mono fun z v => e z v
    have l : HasDerivAt M.radialData.second (D timeAxis F (spine timeAxis u)) u :=
      (spine_deriv h p).congr_of_eventuallyEq d
    rw [bendRate,curvatureRate,l.unique (M.radialData.d_second p),neg_neg,e u p]
  intro r p s q k
  rw [b s q,b r p]
  exact j p q k

theorem slope_point (p : 0 < t) :
    ∃ u ∈ Ioo t (t+2), M.incrementSlope t = M.bendRate u := by
  obtain ⟨u,a,e⟩ := M.radialData.slope_mvt p (M.incrementSlope t)
  have q := M.change_pos p
  have k : M.incrementSlope t * change M.radialData.Y t = change M.radialData.X t :=
    div_mul_cancel₀ _ q.ne'
  refine ⟨u,a,(eq_div_iff (M.second_strict _ (p.trans a.1)).ne').mpr ?_⟩
  linarith only [e,k]

theorem slope_bracket (n : ℕ) :
    M.bendRate (stamp (n+1)) ≤ M.incrementSlope (stamp n) ∧
      M.incrementSlope (stamp n) ≤ M.bendRate (stamp n) := by
  have p := stamp_pos n
  obtain ⟨u,d,e⟩ := M.slope_point p
  rw [e,stamp_next]
  exact ⟨M.bendRate_anti (p.trans d.1) (by simp; linarith) d.2.le,
    M.bendRate_anti p (p.trans d.1) d.1.le⟩

theorem bendRate_limit :
    Tendsto (fun n => M.bendRate (stamp n)) atTop (𝓝 M.energyRate) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' M.incrementSlope_limit
    (M.incrementSlope_limit.comp (tendsto_sub_atTop_nat 1))
  · exact Eventually.of_forall fun n => (M.slope_bracket n).2
  filter_upwards [eventually_ge_atTop 1] with n h
  have u := (M.slope_bracket (n-1)).1
  rwa [Nat.sub_add_cancel h] at u

theorem bendRate_lower (p : 0 < t) : M.energyRate ≤ M.bendRate t := by
  refine le_of_tendsto M.bendRate_limit ?_
  filter_upwards [stamp_limit.eventually (eventually_ge_atTop t)] with n e
  exact M.bendRate_anti p (stamp_pos _) e

/-- At arbitrarily late grid times the scaled rate is within a fixed
factor of its future lower envelope, including between grid points. -/
theorem stable_often : ∃ᶠ n in atTop, M.radialData.StableTime (stamp n) := by
  rw [frequently_atTop]
  intro N
  let q := fun n => (stamp n+2)*M.bendRate (stamp n)
  let S := q '' Ici (max N 50)
  have l : (7:ℝ) ∈ lowerBounds S := by
    rintro _ ⟨n,_,rfl⟩
    unfold q
    linarith only [M.bendRate_floor (stamp_pos n),M.bendRate_pos (stamp_pos n)]
  have a : S.Nonempty := ⟨_,max N 50,mem_Ici.mpr le_rfl,rfl⟩
  have b : 7 ≤ sInf S := le_csInf a l
  obtain ⟨v,⟨n,k,rfl⟩,j⟩ := exists_lt_of_csInf_lt a
    (show sInf S < 100/99*sInf S by linarith only [b])
  obtain ⟨u,h⟩ := max_le_iff.mp (mem_Ici.mp k)
  refine ⟨n,u,?_⟩
  intro r hr
  have f : 100 ≤ stamp n := by
    have e : (50:ℝ) ≤ n := by exact_mod_cast h
    unfold stamp; linarith only [e]
  have d := (stamp_pos n).trans_le hr
  obtain ⟨c,w⟩ := nextIndex_bounds d
  have g : n ≤ nextIndex r := by
    have x := hr.trans c
    unfold stamp at x
    exact_mod_cast (show (n:ℝ) ≤ nextIndex r by linarith only [x])
  have o : sInf S ≤ q (nextIndex r) :=
    csInf_le ⟨_,l⟩ ⟨_,mem_Ici.mpr ((mem_Ici.mp k).trans g),rfl⟩
  have z := M.bendRate_anti d (stamp_pos _) c
  have e := M.bendRate_pos d
  have y : q (nextIndex r) ≤ 26/25 * (r*M.bendRate r) := by
    unfold q
    rw [← mul_assoc]
    exact mul_le_mul (by linarith only [w,f,hr]) z (M.bendRate_pos (stamp_pos _)).le
      (by positivity)
  change 19/20*q n ≤ r*M.bendRate r
  linarith only [j,o,y,mul_pos d e]

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.bendRate_anti
#print axioms WilsonPublicCheck.MatchedModel.bendRate_limit
#print axioms WilsonPublicCheck.MatchedModel.stable_often
