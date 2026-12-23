import math.WilsonSeed

/-!
# Two changes which do not affect the growth

The growth of g(z) M under a transport depends only on the values of g at configurations with
trivial time links (`Limit.quiet_congr`). It does not change if g is replaced by its conditional
average over a spatial link in a slice which the transport does not use (`Limit.heat_slow`).
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open scoped InnerProductSpace
noncomputable section

/-! ## Configurations with trivial time links -/

section
variable [Extra] {G : Type} [Group G]

/-- The configuration with the time links replaced by 1. -/
def quiet (z : Cell → G) (e : Cell) : G := if e.2 = 0 then 1 else z e

theorem quiet_time (z : Cell → G) {e : Cell} (h : e.2 = 0) : quiet z e = 1 := if_pos h

theorem quiet_space (z : Cell → G) {e : Cell} (h : e.2 ≠ 0) : quiet z e = z e := if_neg h

theorem quiet_quiet (z : Cell → G) : quiet (quiet z) = quiet z := by
  funext e
  by_cases h : e.2 = 0
  · rw [quiet_time _ h,quiet_time _ h]
  rw [quiet_space _ h]

theorem quiet_axial (x : Cell → G) : quiet (axial x) = axial x := by
  funext e
  by_cases h : e.2 = 0
  · obtain ⟨v,i⟩ := e
    change i = 0 at h
    subst h
    rw [quiet_time _ rfl,axial_time]
  exact quiet_space _ h

theorem quiet_shift (a : Axis → ℤ) (z : Cell → G) : quiet (shift a z) = shift a (quiet z) := rfl

theorem quiet_along (z : Cell → G) : quiet (reflectAlong 1 z) = reflectAlong 1 (quiet z) := by
  funext e
  have k : (facing e).2 = e.2 := rfl
  by_cases h : e.2 = 0
  · rw [quiet_time _ h,mirror_apply,quiet_time _ (k.trans h),inv_one,ite_self]
  rw [quiet_space _ h,mirror_apply,mirror_apply,quiet_space _ (e := facing e) h]

theorem quiet_update (z : Cell → G) {e : Cell} (h : e.2 ≠ 0) (g : G) :
    quiet (Function.update z e g) = Function.update (quiet z) e g := by
  funext i
  by_cases q : i = e
  · subst q
    rw [quiet_space _ h,Function.update_self,Function.update_self]
  rw [Function.update_of_ne q]
  by_cases t : i.2 = 0
  · rw [quiet_time _ t,quiet_time _ t]
  rw [quiet_space _ t,quiet_space _ t,Function.update_of_ne q]

variable [TopologicalSpace G]

theorem quiet_cont : Continuous (quiet (G := G)) := by
  refine continuous_pi fun e => ?_
  unfold quiet
  split_ifs
  · exact continuous_const
  exact continuous_apply e

theorem axial_quiet [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (P : Measure (Cell → G)) :
    ∀ᵐ z ∂P.map axial, quiet z = z := by
  have ca := axial_cont (G := G)
  exact (ae_map_iff ca.measurable.aemeasurable
    (isClosed_eq quiet_cont continuous_id).measurableSet).mpr (Eventually.of_forall quiet_axial)

end

/-! ## Translations -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

omit [Group G] [TopologicalSpace G] in
theorem update_moved (a : Axis → ℤ) (e : Cell) (x : Cell → G) (g : G) :
    Function.update (shift a x) e g = shift a (Function.update x (moved a e) g) := by
  funext j
  by_cases h : j = e
  · subst h
    simp [shift,moved]
  rw [Function.update_of_ne h,shift,shift]
  exact (Function.update_of_ne (fun q => h (moved_inj a q)) _ _).symm

theorem bond_moved (β : ℝ) (a : Axis → ℤ) (e : Cell) (x : Cell → G) :
    bond R β e (shift a x) = bond R β (moved a e) x := by
  have m (e : Cell) (p : (Axis → ℤ) × Plane) (a : Axis → ℤ) (h : p ∈ around unit e) :
      (p.1 + a,p.2) ∈ around unit (moved a e) := by
    rw [mem_around] at h ⊢
    simp only [Sides.links,grid,Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Prod.ext (add_right_comm _ _ _) rfl))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext (add_right_comm _ _ _) rfl)))
    exact Or.inr (Or.inr (Or.inr rfl))
  unfold bond
  refine congrArg (fun t => Real.exp (-β * t)) ?_
  refine Finset.sum_nbij' (fun p => (p.1 + a,p.2)) (fun p => (p.1 + -a,p.2)) (fun p hp => m e p a hp)
    (fun p hp => ?_) (fun p _ => ?_) (fun p _ => ?_) fun p _ => ?_
  · have k := m (moved a e) p (-a) hp
    have q : moved (-a) (moved a e) = e := Prod.ext (add_neg_cancel_right _ _) rfl
    rwa [q] at k
  · exact Prod.ext (add_neg_cancel_right _ _) rfl
  · exact Prod.ext (neg_add_cancel_right _ _) rfl
  simp only [Sides.face,grid,shift,add_right_comm]

theorem heat_moved [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (β : ℝ) (ν : Measure G)
    [IsProbabilityMeasure ν] (a : Axis → ℤ) (e : Cell) (f : C(Cell → G,ℝ)) (x : Cell → G) :
    heat R β ν e f (shift a x) = heat R β ν (moved a e) (f.comp (shiftMap a)) x := by
  simp only [heat_apply,update_moved,bond_moved]
  rfl

end

/-! ## Links which are not used by the transport -/

section
variable [Extra] {G E : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The map does not use the spatial links of the slice t. -/
def Calm (Λ : (Cell → G) → E →L[ℝ] E) (t : ℤ) : Prop :=
  ∀ z i g, i.1 0 = t → i.2 ≠ 0 → Λ (Function.update z i g) = Λ z

omit [Group G] [TopologicalSpace G] in
theorem Calm.climb {Λ : (Cell → G) → E →L[ℝ] E} {t : ℤ} (h : Calm Λ t) (r n : ℕ) :
    Calm (climb Λ r n) t := by
  induction n with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ n ih =>
    intro z i g hi hs
    have e : shift (ahead r) (Function.update z i g) =
        Function.update (shift (ahead r) z) (i.1 - ahead r,i.2) g := by
      have k := update_moved (ahead r) (i.1 - ahead r,i.2) z g
      have q : moved (ahead r) (i.1 - ahead r,i.2) = i := Prod.ext (sub_add_cancel _ _) rfl
      exact (congrArg (fun j => shift (ahead r) (Function.update z j g)) q).symm.trans k.symm
    change (Λ (Function.update z i g)).comp (WilsonRail.climb Λ r n _) = (Λ z).comp _
    rw [h z i g hi hs,e,ih _ (i.1 - ahead r,i.2) g ?_ hs]
    change (i.1 - ahead r) 0 = t
    rw [Pi.sub_apply,ahead_time,sub_zero,hi]

end

/-! ## Two changes which do not affect the growth -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r : ℕ} {Λ : C(Cell → G,E →L[ℝ] E)} {c : ℝ} {M : E}

omit [Nonempty N] in
/-- The values at configurations with trivial time links determine the growth. -/
theorem _root_.Theory.WilsonVacuum.Limit.quiet_congr [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) {S : Finset Cell} {φ ψ : C(Cell → G,ℝ)}
    (u : Sees S φ) (e : ∀ z, φ (quiet z) = ψ (quiet z))
    (s : Slow (pr P E) (Half E) (trans Λ r) c (times M ψ)) :
    Slow (pr P E) (Half E) (trans Λ r) c (times M φ) := by
  refine s.congr (h.frame a f) ⟨_,a.enter hr (S := S) (fun x y k => ?_) le_rfl⟩
    (Eventually.of_forall fun n => ?_)
  · rw [times_apply,times_apply,u x y k]
  rw [← map_sub,h.pr_times a f]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [axial_quiet P] with z hz
  have q : (φ - ψ) (reflectAlong 1 z) = 0 := by
    rw [← hz,← quiet_along,ContinuousMap.sub_apply,e,sub_self]
  rw [q,zero_mul,zero_mul]
  rfl

omit [Nonempty N] [ν.IsHaarMeasure] in
theorem heat_heat (e : Cell) (φ : C(Cell → G,ℝ)) (z : Cell → G) :
    heat R β ν e (φ - heat R β ν e φ) z = 0 := by
  have k (g : G) : heat R β ν e φ (Function.update z e g) = heat R β ν e φ z := by
    simp only [heat_apply,Function.update_idem]
  have i := heat_int R β ν e z φ.continuous
  have j := heat_int R β ν e z (f := fun _ => 1) continuous_const
  simp only [mul_one] at j
  rw [heat_apply]
  simp only [ContinuousMap.sub_apply,k,mul_sub]
  rw [integral_sub i (j.mul_const _),integral_mul_const,sub_div,
    mul_div_cancel_left₀ _ (heat_mass R β ν e z).ne',heat_apply,sub_self]

omit [Nonempty N] in
/-- **An average over a link which the transport does not use.** -/
theorem _root_.Theory.WilsonVacuum.Limit.heat_null [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) {e : Cell} (he : e.2 ≠ 0)
    (calm : Calm Λ (e.1 0)) {S : Finset Cell} {g : C(Cell → G,ℝ)} (u : Sees S g)
    (z : ∀ z, heat R β ν e g z = 0) :
    ∀ᶠ n in atTop, pr P E (((trans Λ r)^n) (times M g)) (((trans Λ r)^n) (times M g)) = 0 := by
  classical
  filter_upwards [eventually_gt_atTop (S.sup size + size e)] with n hn
  rw [h.pr_times a f]
  have cr := along_cont (G := G) 1
  have cc := climb_cont Λ.continuous r (2*n)
  let σ : Axis → ℤ := ahead (2*n*r)
  have σ0 : σ 0 = 0 := ahead_time _
  have σ1 : σ 1 = ((2*n*r : ℕ) : ℤ) := ahead_side _
  let F : C(Cell → G,ℝ) := ⟨fun z => g (reflectAlong 1 z) * ⟪M,climb Λ r (2*n) z M⟫_ℝ,by fun_prop⟩
  let H : C(Cell → G,ℝ) := g.comp (shiftMap σ)
  let e' : Cell := (e.1 + σ,e.2)
  have still (z : Cell → G) (x : G) : F (Function.update z e' x) = F z := by
    have a1 : climb Λ r (2*n) (Function.update z e' x) = climb Λ r (2*n) z := by
      refine calm.climb r (2*n) z e' x ?_ he
      change (e.1 + σ) 0 = e.1 0
      rw [Pi.add_apply,σ0,add_zero]
    have a2 : g (reflectAlong 1 (Function.update z e' x)) = g (reflectAlong 1 z) := by
      refine u _ _ fun i hi => ?_
      have ne : facing i ≠ e' := fun q => by
        have q1 : (facing i).1 1 = (e.1 + σ) 1 := congrArg (fun e : Cell => e.1 1) q
        rw [Pi.add_apply,σ1,facing_side] at q1
        have b1 := coord_le i 1
        have b2 := Finset.le_sup (f := size) hi
        have b3 := coord_le e 1
        have c1 : 2*n ≤ 2*n*r := Nat.le_mul_of_pos_right _ hr
        split_ifs at q1 <;> omega
      rw [mirror_apply,mirror_apply,Function.update_of_ne ne]
    change g _ * ⟪M,climb Λ r (2*n) _ M⟫_ℝ = _
    rw [a1,a2]
    rfl
  obtain ⟨s,_,v⟩ := a.climb r (2*n)
  have uses : Uses (s ∪ S.image facing ∪ S.image (moved σ)) (F*H) := fun x y k => by
    have a1 := v x y fun i hi =>
      k i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    have a2 : g (reflectAlong 1 x) = g (reflectAlong 1 y) := u _ _ fun i hi => by
      rw [mirror_apply,mirror_apply,k _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hi)))]
    have a3 : g (shift σ x) = g (shift σ y) := u _ _ fun i hi =>
      k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    change g _ * ⟪M,climb Λ r (2*n) x M⟫_ℝ * g (shift σ x) =
      g _ * ⟪M,climb Λ r (2*n) y M⟫_ℝ * g (shift σ y)
    rw [a1,a2,a3]
  have key := h.axial_heat (e := e') he uses
  have zero (z' : Cell → G) : heat R β ν e' (F*H) z' = 0 := by
    have k : heat R β ν e' H z' = 0 := (heat_moved R β ν σ e g z').symm.trans (z _)
    rw [heat_mul R β ν e' F H still,ContinuousMap.mul_apply,k,mul_zero]
  simp only [zero,integral_zero] at key
  rw [key]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ = g _ * ⟪M,climb Λ r (2*n) z M⟫_ℝ * g (shift σ z)
  ring

omit [Nonempty N] [ν.IsHaarMeasure] in
theorem heat_sees {S : Finset Cell} {g : C(Cell → G,ℝ)} (u : Sees S g) (e : Cell) :
    Sees (S ∪ nearby unit e) (heat R β ν e g) :=
  heat_uses (R := R) (β := β) (ν := ν) (e := e) (s := S) (f := g) u

omit [Nonempty N] in
theorem _root_.Theory.WilsonVacuum.Limit.heat_slow [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) {e : Cell} (he : e.2 ≠ 0)
    (calm : Calm Λ (e.1 0)) {S : Finset Cell} {g : C(Cell → G,ℝ)} (u : Sees S g) :
    Slow (pr P E) (Half E) (trans Λ r) c (times M (heat R β ν e g)) ↔
      Slow (pr P E) (Half E) (trans Λ r) c (times M g) := by
  have F := h.frame a f
  have v := heat_sees (R := R) (β := β) (ν := ν) u e
  have w : Sees (S ∪ nearby unit e) (g - heat R β ν e g) := fun x y k =>
    congrArg₂ (· - ·) (u.mono Finset.subset_union_left x y k) (v x y k)
  have n := h.heat_null hr a f (M := M) he calm w (heat_heat e g)
  have enter {ψ : C(Cell → G,ℝ)} {S : Finset Cell} (u : Sees S ψ) :
      ∃ I : ℕ, ((trans Λ r)^I) (times M ψ) ∈ Half E :=
    ⟨_,a.enter hr (S := S) (fun x y k => by rw [times_apply,times_apply,u x y k]) le_rfl⟩
  constructor
  · intro s
    refine s.congr F (enter u) ?_
    rw [← map_sub]
    exact n
  intro s
  refine s.congr F (enter v) ?_
  filter_upwards [n] with n hn
  have q : times M (heat R β ν e g) - times M g = -times M (g - heat R β ν e g) := by
    rw [map_sub,neg_sub]
  rw [q]
  simp only [map_neg,LinearMap.neg_apply,neg_neg]
  exact hn

end

end
end Theory.WilsonRail
