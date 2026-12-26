import math.WilsonWays
import math.WilsonGrowth

/-!
# The overlap of the routes in a box

`box G w` is the loom of all routes in a box of width w. Two independent random routes have at most
L/n common links in the mean, where L is the largest length and n is the number of sites of the
cross section. So the defect of the loom is at most of order L/(b n) (`Loom.defect_le`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite Theory.WilsonStrongCoupling
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonCharge
open Theory.WilsonRoutes hiding site
noncomputable section

section
variable [Extra] {w : ℕ}

/-! ## The loom -/

theorem across_ahead (r : ℕ) {p : Axis → ℤ} (h : p 1 = 0) :
    across r (p + ahead r) = p ∧ across r p = p + ahead r := by
  constructor <;> funext b <;> by_cases k : b = 1
  · subst k
    simp only [across,Function.update_self,Pi.add_apply,ahead_side,h]
    ring
  · simp only [across,Function.update_of_ne k,Pi.add_apply,ahead_ne r k,add_zero]
  · subst k
    simp only [across,Function.update_self,Pi.add_apply,ahead_side,h]
    ring
  simp only [across,Function.update_of_ne k,Pi.add_apply,ahead_ne r k,add_zero]

theorem pos_ahead (h : Deck w) (r : ℕ) : pos (put 0 h) + ahead r = pos (put r h) := by
  have k := pos_up (put 0 h) 1 (t := r) (n := r) (by rw [put_one,zero_add])
  rwa [put_side] at k

/-- A route and its mirror image. -/
def strand (h k : Deck w) : Fin w × Bool → List Step
  | (s,false) => thread h k s
  | (s,true) => turnback (w+1) (thread k h s)

theorem strand_names (h k : Deck w) (s : Fin w) (e : Cell) :
    e ∈ (strand h k (s,true)).map Prod.fst ↔ flip (w+1) e ∈ (thread k h s).map Prod.fst :=
  mem_turnback

theorem strand_length (h k : Deck w) (ω : Fin w × Bool) :
    (strand h k ω).length ≤ (Extra.D+2) * (w+1) := by
  obtain ⟨s,b⟩ := ω
  cases b
  · exact thread_length h k s
  exact (turnback_length _ _).trans_le (thread_length k h s)

theorem thread_flat {h k : Deck w} {s : Fin w} {e : Cell}
    (he : e ∈ (thread h k s).map Prod.fst) : e.1 0 = 0 ∧ e.2 ≠ 0 ∧ 0 ≤ e.1 1 ∧ e.1 1 < w+1 ∧
      (e.2 ≠ 1 → 1 ≤ e.1 1) := by
  have n : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  have := s.isLt
  obtain ⟨t,⟨a,b,c,_⟩ | ⟨i,a,b,_⟩ | ⟨a,b,c,_⟩⟩ := mem_thread he
  · exact ⟨t,a ▸ n,b,by omega,fun q => absurd a q⟩
  · exact ⟨t,a ▸ (ax_deck_ne i).2,by omega,by omega,fun _ => by omega⟩
  exact ⟨t,a ▸ n,by omega,c,fun q => absurd a q⟩

/-- All routes in a box of width w. -/
def box (G : Type) [Group G] (w : ℕ) : Loom G (Deck w) (Fin w × Bool) (w+1) where
  site h := pos (put 0 h)
  way := strand
  turn := Equiv.prodCongr (Equiv.refl _) Equiv.boolNot
  time h := by rw [pos,put_zero]; rfl
  side h := by rw [pos,put_one]; rfl
  route h k := by
    have p1 (h : Deck w) : pos (put 0 h) 1 = 0 := by rw [pos,put_one]; rfl
    rintro ⟨s,_ | _⟩
    · rw [pos_ahead]
      exact thread_route h k s
    have r := turnback_route (w+1) (thread_route k h s)
    rwa [← pos_ahead,(across_ahead _ (p1 h)).1,(across_ahead _ (p1 k)).2] at r
  nodup h k := by
    rintro ⟨s,_ | _⟩
    · exact thread_nodup h k s
    exact turnback_nodup _ (thread_nodup k h s)
  flat h k := by
    rintro ⟨s,_ | _⟩ a ha
    · obtain ⟨p,q,c,d,_⟩ := thread_flat (List.mem_map_of_mem ha)
      exact ⟨p,q,c,by push_cast; exact d⟩
    obtain ⟨p,q,c,d,f⟩ := thread_flat ((strand_names h k s a.1).mp (List.mem_map_of_mem ha))
    rw [flip_ne _ _ (Ne.symm WilsonMidplane.apart)] at p
    rw [flip_axis] at q f
    rw [flip_side] at c d f
    refine ⟨p,q,?_⟩
    by_cases j : a.1.2 = 1
    · rw [ite_eq_left j] at c d
      push_cast at c d ⊢
      omega
    have f' := f j
    rw [ite_eq_right j] at c d f'
    push_cast at c d f' ⊢
    omega
  mirror h k := by
    rintro ⟨s,_ | _⟩ z
    · exact hol_turnback (w+1) (thread h k s) z
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    have e := hol_turnback (w+1) (thread k h s) (reflectAlong 1 (shift (ahead (w+1)) z))
    rw [shift_mirror'] at e
    exact (inv_eq_iff_eq_inv.mpr e).symm

/-! ## The number of routes through a link -/

theorem thread_count (e : Cell) : (∑ h : Deck w, ∑ k : Deck w, ∑ s : Fin w,
    if e ∈ (thread h k s).map Prod.fst then 1 else 0) ≤ Fintype.card (Deck w) * w := by
  classical
  let F := Finset.univ.filter fun q : Deck w × Deck w × Fin w =>
    e ∈ (thread q.1 q.2.1 q.2.2).map Prod.fst
  have c : (∑ h : Deck w, ∑ k : Deck w, ∑ s : Fin w,
      if e ∈ (thread h k s).map Prod.fst then 1 else 0) = F.card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
  have b (f : Deck w × Deck w × Fin w → Deck w × Fin w) (i : Set.InjOn f F) :
      F.card ≤ Fintype.card (Deck w) * w := by
    have k := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) i
    rwa [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at k
  have m {h k : Deck w} {s : Fin w} (hq : (h,k,s) ∈ (F : Set (Deck w × Deck w × Fin w))) :
      e ∈ (thread h k s).map Prod.fst := (Finset.mem_filter.mp hq).2
  rw [c]
  rcases axis_cases e.2 with j | j | ⟨i,j⟩
  · refine b (fun q => (q.1,q.2.2)) ?_
    rintro ⟨h,k,s⟩ hq
    exact absurd j (thread_flat (m hq)).2.1
  · have n (i : Fin (Extra.D+1)) : e.2 ≠ ax (i.val+2) := fun q =>
      (ax_deck_ne i).1 (q.symm.trans j)
    refine b (fun q => (if e.1 1 < q.2.2.val+1 then q.2.1 else q.1,q.2.2)) ?_
    rintro ⟨h,k,s⟩ hq ⟨h',k',s'⟩ hq' r
    obtain ⟨r1,r2⟩ := Prod.mk.inj r
    dsimp only at r1 r2
    subst r2
    by_cases t : e.1 1 < s.val+1
    · rw [ite_eq_left t,ite_eq_left t] at r1
      subst r1
      obtain ⟨_,⟨_,_,_,u⟩ | ⟨i,a,_⟩ | ⟨_,a,_⟩⟩ := mem_thread (m hq)
      · obtain ⟨_,⟨_,_,_,u'⟩ | ⟨i,a,_⟩ | ⟨_,a,_⟩⟩ := mem_thread (m hq')
        · have : h = h' := funext fun l => Fin.ext (by have := (u l).symm.trans (u' l); omega)
          rw [this]
        · exact absurd a (n i)
        omega
      · exact absurd a (n i)
      omega
    rw [ite_eq_right t,ite_eq_right t] at r1
    subst r1
    obtain ⟨_,⟨_,_,a,_⟩ | ⟨i,a,_⟩ | ⟨_,_,_,u⟩⟩ := mem_thread (m hq)
    · omega
    · exact absurd a (n i)
    obtain ⟨_,⟨_,_,a,_⟩ | ⟨i,a,_⟩ | ⟨_,_,_,u'⟩⟩ := mem_thread (m hq')
    · omega
    · exact absurd a (n i)
    have : k = k' := funext fun l => Fin.ext (by have := (u l).symm.trans (u' l); omega)
    rw [this]
  have n : e.2 ≠ 1 := fun q => (ax_deck_ne i).1 (j.symm.trans q)
  have mid {h k : Deck w} {s : Fin w} (hq : (h,k,s) ∈ (F : Set (Deck w × Deck w × Fin w))) :
      e.1 1 = s.val+1 ∧ (∀ l, l < i → e.1 (ax (l.val+2)) = k l) ∧
        ∀ l, i < l → e.1 (ax (l.val+2)) = h l := by
    obtain ⟨_,⟨a,_⟩ | ⟨i',a,b⟩ | ⟨a,_⟩⟩ := mem_thread (m hq)
    · exact absurd a n
    · have q := congrArg Fin.val (j.symm.trans a)
      rw [ax_deck,ax_deck] at q
      have : i = i' := Fin.ext (by omega)
      subst this
      exact b
    exact absurd a n
  refine b (fun q => (fun l => if l ≤ i then q.1 l else q.2.1 l,q.2.1 i)) ?_
  rintro ⟨h,k,s⟩ hq ⟨h',k',s'⟩ hq' r
  obtain ⟨r1,r2⟩ := Prod.mk.inj r
  dsimp only at r2
  obtain ⟨a,b1,b2⟩ := mid hq
  obtain ⟨a',b1',b2'⟩ := mid hq'
  have es : s = s' := Fin.ext (by omega)
  have eh : h = h' := funext fun l => by
    by_cases t : l ≤ i
    · have := congrFun r1 l
      dsimp only at this
      rwa [ite_eq_left t,ite_eq_left t] at this
    exact Fin.ext (by have := (b2 l (not_le.mp t)).symm.trans (b2' l (not_le.mp t)); omega)
  have ek : k = k' := funext fun l => by
    rcases lt_trichotomy l i with t | t | t
    · exact Fin.ext (by have := (b1 l t).symm.trans (b1' l t); omega)
    · rw [t,r2]
    have := congrFun r1 l
    dsimp only at this
    rwa [ite_eq_right (not_le.mpr t),ite_eq_right (not_le.mpr t)] at this
  rw [es,eh,ek]

/-- A link lies on at most n |Ω| routes of the box. -/
theorem box_count (e : Cell) : (∑ h : Deck w, ∑ k : Deck w, ∑ ω : Fin w × Bool,
    if e ∈ (strand h k ω).map Prod.fst then 1 else 0) ≤
      Fintype.card (Deck w) * Fintype.card (Fin w × Bool) := by
  classical
  have a := thread_count (w := w) e
  have b := thread_count (w := w) (flip (w+1) e)
  rw [Finset.sum_comm] at b
  have s : (∑ h : Deck w, ∑ k : Deck w, ∑ ω : Fin w × Bool,
      if e ∈ (strand h k ω).map Prod.fst then 1 else 0) =
      (∑ h : Deck w, ∑ k : Deck w, ∑ s : Fin w,
        if flip (w+1) e ∈ (thread k h s).map Prod.fst then 1 else 0) +
      ∑ h : Deck w, ∑ k : Deck w, ∑ s : Fin w, if e ∈ (thread h k s).map Prod.fst then 1 else 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_bool]
    exact congrArg₂ _ (if_congr (strand_names h k s e) rfl rfl) rfl
  rw [s,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  linarith only [a,b]

end

/-! ## The mean number of common links -/

theorem pow_excess {x : ℝ} (hx : 0 ≤ x) {c L : ℕ} (h : c ≤ L) :
    (1 + x)^c - 1 ≤ c * (x * Real.exp (x*L)) := by
  have h' : (c : ℝ) ≤ L := Nat.cast_le.mpr h
  have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  have a : (1 + x)^c ≤ Real.exp (c*x) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [Real.add_one_le_exp x]) c
  have b : Real.exp (c*x) - 1 ≤ c * x * Real.exp (c*x) := by
    have k := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(c*x))) (Real.exp_pos (c*x)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at k
    linarith only [k]
  have d : Real.exp (c*x) ≤ Real.exp (x*L) :=
    Real.exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h' hx)
  have e := mul_le_mul_of_nonneg_left d (mul_nonneg c0 hx)
  linarith only [a,b,e]

section
variable [Extra] {G Λ Ω : Type} [Group G] [Fintype Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω]
  {r : ℕ} (T : Loom G Λ Ω r)

omit [Fintype Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] in
theorem Loom.common_le {L : ℕ} (len : ∀ h k ω, (T.way h k ω).length ≤ L) (h h' : Λ) (ω : Ω)
    (k k' : Λ) (ω' : Ω) : (common (T.way h h' ω) (T.way k k' ω')).card ≤ L :=
  (Finset.card_le_card Finset.inter_subset_left).trans
    ((List.toFinset_card_le _).trans ((List.length_map _).trans_le (len h h' ω)))

omit [Nonempty Λ] [Nonempty Ω] in
/-- The common links of one route with all routes. -/
theorem Loom.common_sum {L : ℕ} (len : ∀ h k ω, (T.way h k ω).length ≤ L)
    (cnt : ∀ e : Cell, (∑ h, ∑ k, ∑ ω, if e ∈ (T.way h k ω).map Prod.fst then 1 else 0) ≤
      Fintype.card Λ * Fintype.card Ω) (h h' : Λ) (ω : Ω) :
    ∑ k, ∑ k', ∑ ω', (common (T.way h h' ω) (T.way k k' ω')).card ≤
      L * (Fintype.card Λ * Fintype.card Ω) := by
  classical
  let S := names (T.way h h' ω)
  have e (k k' : Λ) (ω' : Ω) : (common (T.way h h' ω) (T.way k k' ω')).card =
      ∑ e ∈ S, if e ∈ (T.way k k' ω').map Prod.fst then 1 else 0 := by
    rw [← Finset.card_filter]
    refine congrArg _ (Finset.ext fun i => ?_)
    rw [common,Finset.mem_inter,Finset.mem_filter]
    exact and_congr_right fun _ => List.mem_toFinset
  simp only [e]
  calc ∑ k, ∑ k', ∑ ω', ∑ e ∈ S, (if e ∈ (T.way k k' ω').map Prod.fst then 1 else 0) =
        ∑ k, ∑ k', ∑ e ∈ S, ∑ ω', if e ∈ (T.way k k' ω').map Prod.fst then 1 else 0 :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => Finset.sum_comm
    _ = ∑ k, ∑ e ∈ S, ∑ k', ∑ ω', if e ∈ (T.way k k' ω').map Prod.fst then 1 else 0 :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ e ∈ S, ∑ k, ∑ k', ∑ ω', if e ∈ (T.way k k' ω').map Prod.fst then 1 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _ ∈ S, Fintype.card Λ * Fintype.card Ω := Finset.sum_le_sum fun e _ => cnt e
    _ = S.card * (Fintype.card Λ * Fintype.card Ω) := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _
      ((List.toFinset_card_le _).trans ((List.length_map _).trans_le (len h h' ω)))

variable {N : Type} [Fintype N] {b : ℝ}

omit [Fintype Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] in
theorem Loom.excess_common (hb : 0 < b) {L : ℕ} (len : ∀ h k ω, (T.way h k ω).length ≤ L)
    (h h' : Λ) (ω : Ω) (k k' : Λ) (ω' : Ω) : T.excess N b h h' ω k k' ω' ≤
      (common (T.way h h' ω) (T.way k k' ω')).card *
        (2*Fintype.card N/b * Real.exp (2*Fintype.card N/b*L)) :=
  pow_excess (by positivity) (T.common_le len h h' ω k k' ω')

omit [Fintype Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] in
/-- The largest effect of the noise. -/
theorem Loom.excess_le (hb : 0 < b) {L : ℕ} (len : ∀ h k ω, (T.way h k ω).length ≤ L)
    (h h' : Λ) (ω : Ω) (k k' : Λ) (ω' : Ω) : T.excess N b h h' ω k k' ω' ≤
      L * (2*Fintype.card N/b * Real.exp (2*Fintype.card N/b*L)) :=
  (T.excess_common hb len h h' ω k k' ω').trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (T.common_le len h h' ω k k' ω')) (by positivity))

/-- **The mean effect of the noise.** -/
theorem Loom.defect_le (hb : 0 < b) {L : ℕ} (len : ∀ h k ω, (T.way h k ω).length ≤ L)
    (cnt : ∀ e : Cell, (∑ h, ∑ k, ∑ ω, if e ∈ (T.way h k ω).map Prod.fst then 1 else 0) ≤
      Fintype.card Λ * Fintype.card Ω) : T.defect N b ≤
        L * (2*Fintype.card N/b * Real.exp (2*Fintype.card N/b*L)) / Fintype.card Λ := by
  let y := 2*Fintype.card N/b * Real.exp (2*Fintype.card N/b*L)
  have y0 : 0 ≤ y := by positivity
  have n0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have m0 : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have one (h h' : Λ) (ω : Ω) : ∑ k, ∑ k', ∑ ω', T.excess N b h h' ω k k' ω' ≤
      L * (Fintype.card Λ * Fintype.card Ω) * y := by
    have c : ((∑ k, ∑ k', ∑ ω', (common (T.way h h' ω) (T.way k k' ω')).card : ℕ) : ℝ) ≤
        (L * (Fintype.card Λ * Fintype.card Ω) : ℕ) := Nat.cast_le.mpr (T.common_sum len cnt h h' ω)
    push_cast at c
    refine le_trans ?_ (mul_le_mul_of_nonneg_right c y0)
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun ω' _ =>
      T.excess_common hb len h h' ω k k' ω'
  have s : ∑ h, ∑ k, ∑ h', ∑ k', ∑ ω, ∑ ω', T.excess N b h h' ω k k' ω' =
      ∑ h, ∑ h', ∑ ω, ∑ k, ∑ k', ∑ ω', T.excess N b h h' ω k k' ω' := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    calc ∑ k, ∑ k', ∑ ω, ∑ ω', T.excess N b h h' ω k k' ω' =
          ∑ k, ∑ ω, ∑ k', ∑ ω', T.excess N b h h' ω k k' ω' :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [Loom.defect,s,div_le_div_iff₀ (by positivity) n0]
  have t := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => Finset.sum_le_sum
    fun h' (_ : h' ∈ Finset.univ) => Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => one h h' ω
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  refine (mul_le_mul_of_nonneg_right t n0.le).trans_eq ?_
  change _ = L * y * _
  ring

end

end
end Theory.WilsonLoom
