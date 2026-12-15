import FromAxioms.TestCones

/-!
# Finite mixtures suffice for the product argument

Only the right cone needs to be closed. At a nonextreme normalized
state subtract as much of each end of a chord as possible. Both
remainders have strictly smaller order ideals. Induction on dimension
gives an exact finite decomposition, so the joint device never has to
realize a limit of preparations.
-/
namespace FromAxioms.FiniteMixtures
open StateCount Apart Products TestCones Set
open scoped TensorProduct
noncomputable section

variable {B : StateCount.System}

/-- Directions bounded above and below by a multiple of the preparation. -/
def ideal (x : B.Space) : Submodule ℝ B.Space where
  carrier := {w | ∃ r : ℝ, 0 ≤ r ∧ r • x - w ∈ B.cone ∧ r • x + w ∈ B.cone}
  zero_mem' := ⟨0,le_rfl,by simpa using (show (0 : B.Space) ∈ B.cone from B.zero),
    by simpa using (show (0 : B.Space) ∈ B.cone from B.zero)⟩
  add_mem' := by
    rintro a b ⟨r,hr,hra,hrb⟩ ⟨s,hs,hsa,hsb⟩
    refine ⟨r+s,add_nonneg hr hs,?_,?_⟩
    · rw [add_smul,show r • x + s • x - (a+b) = r • x - a + (s • x - b) by abel]
      exact B.plus hra hsa
    · rw [add_smul,add_add_add_comm]
      exact B.plus hrb hsb
  smul_mem' := by
    rintro c a ⟨r,hr,hra,hrb⟩
    rcases le_total 0 c with hc|hc
    · refine ⟨c*r,mul_nonneg hc hr,?_,?_⟩
      · rw [mul_smul,← smul_sub]; exact B.scale hra c hc
      · rw [mul_smul,← smul_add]; exact B.scale hrb c hc
    · have hn := neg_nonneg.mpr hc
      refine ⟨-c*r,mul_nonneg hn hr,?_,?_⟩
      · rw [mul_smul,sub_eq_add_neg,← neg_smul,← smul_add]; exact B.scale hrb _ hn
      · rw [mul_smul,show -c • (r • x) + c • a = -c • (r • x - a) by
          rw [smul_sub,neg_smul,neg_smul]; abel]
        exact B.scale hra _ hn

theorem ideal_scale (x : B.Space) {r : ℝ} (hr : 0 ≤ r) : ideal (r • x) ≤ ideal x := by
  rintro a ⟨s,hs,h,h'⟩
  exact ⟨s*r,mul_nonneg hs hr,by rwa [mul_smul],by rwa [mul_smul]⟩

theorem ideal_mono {x y : B.Space} (hy : x - y ∈ B.cone) : ideal y ≤ ideal x := by
  rintro a ⟨r,hr,h,h'⟩
  have hh : r • (x-y) ∈ B.cone := B.scale hy r hr
  rw [smul_sub] at hh
  refine ⟨r,hr,?_,?_⟩
  · rw [show r • x - a = (r • x - r • y) + (r • y - a) by abel]
    exact B.plus hh h
  · rw [show r • x + a = (r • x - r • y) + (r • y + a) by abel]
    exact B.plus hh h'

variable (v : Weight B)

theorem endpoint (hc : ClosedCone B) {x a : B.Space} (hx : x ∈ base v) (ha : a ∈ base v)
    {r : ℝ} (hr : 0 < r) (h : x - r • a ∈ B.cone) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ x - t • a ∈ B.cone ∧ ideal (x - t • a) < ideal x := by
  let S := {t : ℝ | 0 ≤ t ∧ x - t • a ∈ B.cone}
  have hs : IsClosed S := by
    let C := coords B.Space
    have he : S = Ici 0 ∩ (fun t : ℝ => C x - t • C a) ⁻¹' (C '' B.cone) := by
      ext t
      simp only [S,mem_ofPred,mem_inter_iff,mem_Ici,mem_preimage,← map_smul,← map_sub,
        C.injective.mem_set_image]
    rw [he]
    exact isClosed_Ici.inter (hc.preimage (by fun_prop))
  have hi : S ⊆ Icc (0:ℝ) 1 := by
    rintro t ⟨ht,ht'⟩
    have hn : 0 ≤ v.total (x - t • a) := by
      by_cases hz : x - t • a = 0
      · rw [hz,map_zero]
      · exact (v.pos _ ht' hz).le
    rw [map_sub,map_smul,hx.2,ha.2,smul_eq_mul,mul_one] at hn
    exact ⟨ht,sub_nonneg.mp hn⟩
  have hr' : r ∈ S := ⟨hr.le,h⟩
  obtain ⟨t,ht,hm⟩ := (isCompact_Icc.of_isClosed_subset hs hi).exists_isMaxOn
    ⟨r,hr'⟩ continuous_id.continuousOn
  have ht' : 0 < t := hr.trans_le (hm hr')
  refine ⟨t,ht',(hi ht).2,ht.2,ideal_mono ?_,?_⟩
  · rw [sub_sub_cancel]; exact B.scale ha.1 t ht'.le
  intro hle
  have hmem : r • a ∈ ideal x := ⟨1,zero_le_one,by rwa [one_smul],
    by rw [one_smul]; exact B.plus hx.1 (B.scale ha.1 r hr.le)⟩
  have ha' : a ∈ ideal (x - t • a) := by
    simpa only [inv_smul_smul₀ hr.ne'] using (ideal _).smul_mem r⁻¹ (hle hmem)
  obtain ⟨s,hs',hs₁,_⟩ := ha'
  have hp : 0 < s+1 := by linarith
  have hp' := inv_pos.mpr hp
  have hnew : t + (s+1)⁻¹ ∈ S := by
    refine ⟨(add_pos ht' hp').le,?_⟩
    have hn : (s+1) • (x-t • a) - a ∈ B.cone := by
      rw [add_smul,one_smul,add_sub_right_comm]
      exact B.plus hs₁ ht.2
    have hh : (s+1)⁻¹ • ((s+1) • (x-t • a) - a) ∈ B.cone := B.scale hn _ hp'.le
    rw [smul_sub,inv_smul_smul₀ hp.ne'] at hh
    rw [add_smul,← sub_sub]
    exact hh
  exact (not_le.mpr (lt_add_of_pos_right t hp')) (hm hnew)

/-- Any property closed under finite positive sums passes from the
normalized extreme points to the entire cone. -/
theorem induction (hc : ClosedCone B) (P : B.Space → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (scale : ∀ r : ℝ, 0 ≤ r → ∀ a, P a → P (r • a))
    (extreme : ∀ a ∈ (base v).extremePoints ℝ, P a)
    (z : B.Space) (hz : z ∈ B.cone) : P z := by
  generalize hn : Module.finrank ℝ (ideal z) = n
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases h0 : z = 0
    · rw [h0]; exact zero
    obtain ⟨x,hx,he⟩ := normalize v hz h0
    have hle : ideal x ≤ ideal z := by
      have h := ideal_scale z (inv_pos.mpr (v.pos _ hz h0)).le
      have hh : (v.total z)⁻¹ • z = x := by
        conv_lhs => arg 2; rw [he]
        exact inv_smul_smul₀ (v.pos _ hz h0).ne' x
      rwa [hh] at h
    have step (y) (hy : y ∈ B.cone) (hlt : ideal y < ideal x) : P y :=
      ih _ ((Submodule.finrank_lt_finrank_of_lt (hlt.trans_le hle)).trans_eq hn) y hy rfl
    suffices P x from he.symm ▸ scale (v.total z) (v.pos _ hz h0).le x this
    by_cases hx' : x ∈ (base v).extremePoints ℝ
    · exact extreme _ hx'
    rw [mem_extremePoints_iff_left, and_iff_right hx] at hx'
    push Not at hx'
    obtain ⟨a,ha,b,hb,⟨r,s,hr,hs,hrs,hsum⟩,hne⟩ := hx'
    obtain ⟨p,hp,hp',ha',ha''⟩ := endpoint v hc hx ha hr (by
      rw [← hsum,add_sub_cancel_left]; exact B.scale hb.1 _ hs.le)
    obtain ⟨q,hq,hq',hb',hb''⟩ := endpoint v hc hx hb hs (by
      rw [← hsum,add_sub_cancel_right]; exact B.scale ha.1 _ hr.le)
    have hp1 : p < 1 := lt_of_le_of_ne hp' (by
      intro h
      rw [h,one_smul] at ha'
      have ha0 := v.pos _ ha' (sub_ne_zero.mpr (Ne.symm hne))
      rw [map_sub,hx.2,ha.2,sub_self] at ha0
      exact lt_irrefl _ ha0)
    let c := q*r+p*s-p*q
    have hpos : 0 < c := by
      have h : c = q*r*(1-p) + p*s*(1-q) := by
        unfold c
        linear_combination (p*q) * hrs
      rw [h]
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hq hr) (sub_pos.mpr hp1))
        (mul_nonneg (mul_pos hp hs).le (sub_nonneg.mpr hq'))
    have h := add _ _ (scale _ (mul_pos hq hr).le _ (step _ ha' ha''))
      (scale _ (mul_pos hp hs).le _ (step _ hb' hb''))
    have hid : (q*r) • (x - p • a) + (p*s) • (x - q • b) = c • x := by
      rw [← hsum]
      unfold c
      module
    rw [hid] at h
    simpa only [inv_smul_smul₀ hpos.ne'] using scale _ (inv_pos.mpr hpos).le _ h

variable {A P : StateCount.System} (T : LocalTomography A B P) (u : Weight A) (E : Tests A)

/-- The closedness of the joint cone and the compactness of the base
can both be dropped from the product proof. -/
theorem products_iff (hs : Separates E) (hc : Conditions T u E) (hb : ClosedCone B) :
    ProductPreparations T ↔ Compatible T u v E := by
  refine ⟨compatible_of_products T u v E,?_⟩
  intro h x hx y hy
  by_cases h0 : x = 0
  · exact ⟨0,P.zero,by simp [h0]⟩
  obtain ⟨a,ha,he⟩ := normalize u hx h0
  have hprod : a ⊗ₜ[ℝ] y ∈ T.table '' P.cone := by
    refine induction v hb (fun b => a ⊗ₜ[ℝ] b ∈ T.table '' P.cone) ?_ ?_ ?_ ?_ y hy
    · exact ⟨0,P.zero,by simp⟩
    · rintro b c ⟨w,hw,hw'⟩ ⟨z,hz,hz'⟩
      exact ⟨w+z,P.plus hw hz,by rw [map_add,hw',hz',TensorProduct.tmul_add]⟩
    · rintro r hr b ⟨z,hz,hz'⟩
      exact ⟨r • z,P.scale hz r hr,by rw [map_smul,hz',TensorProduct.tmul_smul]⟩
    · intro b he'
      obtain ⟨z,hz⟩ := h a ha b he'.1
      exact ⟨z,hz.1,product_of_extreme T u v E (span_tests E hs) hc he' hz⟩
  obtain ⟨z,hz,hz'⟩ := hprod
  exact ⟨u.total x • z,P.scale hz _ (u.pos _ hx h0).le,
    by rw [map_smul,hz',TensorProduct.smul_tmul',← he]⟩

theorem products_of_labs {I J : Type*} (D : TestsFor A) (R : TestsFor B)
    (hc : Complete R.tests) (ho : Odds T D.tests R.tests)
    (labs : SeparateLabs T D.weight R.weight D.tests I J) : ProductPreparations T :=
  (products_iff R.weight T D.weight D.tests D.separates (conditioning T D R hc ho)
    (closed_of_complete hc)).mpr (compatible_of_labs T _ _ _ labs)

/-- If every bounded test is available on the right, closedness of
that local cone suffices. No hypothesis is placed on joint limits. -/
theorem products_of_unrestricted {I J : Type*} (D : TestsFor A) (R : TestsFor B)
    (hu : R.Unrestricted) (hb : ClosedCone B) (ho : Odds T D.tests R.tests)
    (labs : SeparateLabs T D.weight R.weight D.tests I J) : ProductPreparations T :=
  products_of_labs T D R ((R.complete_iff_closed hu).mpr hb) ho labs

end
end FromAxioms.FiniteMixtures
