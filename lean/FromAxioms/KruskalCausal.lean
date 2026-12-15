import FromAxioms.KruskalMetric

/-!
# Causal order in the four Kruskal regions

Keep the point on the unit two-sphere, so the necessity argument includes
nonradial paths. For fixed angles the coordinate inequalities are also
sufficient. Reachability allows finitely many differentiable pieces.
-/

namespace FromAxioms.KruskalCausal
noncomputable section
open Set KruskalRadius KruskalMetric

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Direction := Metric.sphere (0 : Space) 1
abbrev Event := Plane × Direction

def Piece (R : ℝ) (γ : ℝ → Event) (a b : ℝ) : Prop :=
  ContinuousOn γ (Icc a b) ∧ (∀ t ∈ Icc a b, (γ t).1 ∈ region) ∧
  ∀ t ∈ Ioo a b, ∃ u v : ℝ, ∃ w : Space,
    HasDerivAt (fun s => (γ s).1.1) u t ∧
    HasDerivAt (fun s => (γ s).1.2) v t ∧
    HasDerivAt (fun s => ((γ s).2 : Space)) w t ∧
    Future R (γ t).1 (u,v) (‖w‖^2)

def Segment (R : ℝ) (p q : Event) : Prop :=
  ∃ γ a b, a ≤ b ∧ Piece R γ a b ∧ γ a = p ∧ γ b = q

def Reach (R : ℝ) := Relation.ReflTransGen (Segment R)

variable {R : ℝ} {p q : Event}

private theorem endpoints {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,hf,_⟩ := hd t ht
      exact hf.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨d,hf,h⟩ := hd t ht
    rwa [hf.deriv]
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem causal_piece (hR : 0 < R) (h : Segment R p q) : p.1 ≤ q.1 := by
  obtain ⟨γ,a,b,hab,⟨hc,hr,hv⟩,rfl,rfl⟩ := h
  constructor
  · refine endpoints hab hc.fst.fst ?_
    intro t ht
    obtain ⟨u,v,w,hu,_,_,hk⟩ := hv t ht
    exact ⟨u, hu, (cone hR (hr t (Ioo_subset_Icc_self ht)) (sq_nonneg _) hk).1⟩
  · refine endpoints hab hc.fst.snd ?_
    intro t ht
    obtain ⟨u,v,w,_,hv',_,hk⟩ := hv t ht
    exact ⟨v, hv', (cone hR (hr t (Ioo_subset_Icc_self ht)) (sq_nonneg _) hk).2⟩

theorem causal (hR : 0 < R) (h : Reach R p q) : p.1 ≤ q.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (causal_piece hR h)

theorem box {z x y : Plane} (hx : x ∈ region) (hy : y ∈ region)
    (hl : x ≤ z) (hu : z ≤ y) : z ∈ region := by
  change z.1 * z.2 < 1
  rcases le_total 0 z.1 with h | h
  · rcases le_total 0 z.2 with k | k
    · exact (mul_le_mul hu.1 hu.2 k (h.trans hu.1)).trans_lt hy
    · exact (mul_nonpos_of_nonneg_of_nonpos h k).trans_lt zero_lt_one
  · rcases le_total 0 z.2 with k | k
    · exact (mul_nonpos_of_nonpos_of_nonneg h k).trans_lt zero_lt_one
    · exact ((mul_le_mul_of_nonpos_right hl.1 k).trans
        (mul_le_mul_of_nonpos_left hl.2 (hl.1.trans h))).trans_lt hx

def ray (p : Event) (X : Plane) (t : ℝ) : Event :=
  ((p.1.1 + t * X.1, p.1.2 + t * X.2), p.2)

theorem ray_piece (hR : 0 < R) (p : Event) (X : Plane) (hX : 0 ≤ X) {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, (ray p X t).1 ∈ region) : Piece R (ray p X) a b := by
  refine ⟨by unfold ray; fun_prop, hd, fun t ht => ⟨X.1,X.2,0,?_,?_,?_,?_⟩⟩
  · simpa only [one_mul, ray] using! ((hasDerivAt_id' t).mul_const X.1).const_add p.1.1
  · simpa only [one_mul, ray] using! ((hasDerivAt_id' t).mul_const X.2).const_add p.1.2
  · exact hasDerivAt_const t (p.2 : Space)
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (radial hR (hd t (Ioo_subset_Icc_self ht)) X).mpr hX

theorem same_angle (hR : 0 < R) (hp : p.1 ∈ region) (hq : q.1 ∈ region) (hn : p.2 = q.2) :
    Reach R p q ↔ p.1 ≤ q.1 := by
  refine ⟨causal hR, fun h => Relation.ReflTransGen.single ?_⟩
  refine ⟨ray p (q.1 - p.1),0,1,zero_le_one,ray_piece hR _ _ (sub_nonneg.mpr h) ?_,?_,?_⟩
  · intro t ht
    apply box hp hq
    · exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h.1)),
        le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h.2))⟩
    · simp only [ray, Prod.fst_sub, Prod.snd_sub]
      constructor <;> nlinarith [ht.2,h.1,h.2]
  · simp [ray]
  · simp [ray, hn]

/-- The signs (U positive, V positive) label the four open regions.
Their product order puts the white hole below the two incomparable
exteriors, and the black hole above both. -/
abbrev Part := Bool × Bool
def white : Part := (false,false)
def exteriorR : Part := (false,true)
def exteriorL : Part := (true,false)
def black : Part := (true,true)

def sign (x : ℝ) (b : Bool) := if b then 0 < x else x < 0
def within (z : Plane) (i : Part) := z ∈ region ∧ sign z.1 i.1 ∧ sign z.2 i.2

theorem classification (hR : 0 < R) {z : Plane} (hz : z ∈ region) :
    (R < radius R z ↔ within z exteriorR ∨ within z exteriorL) ∧
    (radius R z < R ↔ within z white ∨ within z black) ∧
    (radius R z = R ↔ z.1 = 0 ∨ z.2 = 0) := by
  rw [outside hR hz, inside hR hz, crossing hR hz, mul_neg_iff, mul_pos_iff]
  simp only [within, hz, true_and, exteriorR, exteriorL, white, black, sign,
    Bool.false_eq_true, ↓reduceIte]
  tauto

private def sample (b : Bool) : ℝ := if b then 1/2 else -1/2
private def rep (i : Part) : Plane := (sample i.1, sample i.2)

private theorem belongs (i : Part) : within (rep i) i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [within, sign, rep, sample, region]

private theorem ordered_sign {x y : ℝ} {i j : Bool} (hx : sign x i) (hy : sign y j)
    (h : x ≤ y) : i ≤ j := by
  cases i <;> cases j <;> simp_all [sign]
  linarith

theorem transitions (hR : 0 < R) (n : Direction) (i j : Part) :
    (∃ z w, within z i ∧ within w j ∧ Reach R (z,n) (w,n)) ↔ i ≤ j := by
  constructor
  · rintro ⟨z,w,hz,hw,h⟩
    have ht := causal hR h
    exact ⟨ordered_sign hz.2.1 hw.2.1 ht.1, ordered_sign hz.2.2 hw.2.2 ht.2⟩
  · intro h
    have hm : Monotone sample := by
      intro a b hab
      cases a <;> cases b <;> norm_num [sample] at *
      exact (show ¬true ≤ false from by decide) hab
    exact ⟨rep i, rep j, belongs i, belongs j,
      (same_angle (p := (rep i,n)) (q := (rep j,n)) hR (belongs i).1 (belongs j).1 rfl).mpr ⟨hm h.1, hm h.2⟩⟩

end
end FromAxioms.KruskalCausal
