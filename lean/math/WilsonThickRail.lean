import math.WilsonField
import math.WilsonAmplitude
import math.WilsonHalfDecay

/-!
# The energy of a thick rail

A track is a unitary transport from a site q to the site q + m e_1 which uses only links between
its end points. It lies in the slices t+1, t+2, … of the axis 0. Seen from the other direction it
is a string of length m with static charges at its ends, which moves along the axis 0. So its
pairing with its mirror image at x_0 = 1/2 is at most N exp(-σm)^(2t+1) (`Limit.track_bound`).
The product of n translates of a track is a track (`Track.tower`). This gives the decay of the
products of a thick rail (`Limit.track_stack`).
-/

set_option autoImplicit false

namespace Theory.WilsonThick
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling Theory.WilsonRail
open Theory.WilsonCayley Theory.WilsonField
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## The pairing of unitary matrices -/

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- The real part of the trace of u* v. -/
def duet (u v : Uni N) : ℝ := ⟪ofMat (u : Matrix N N ℂ),ofMat (v : Matrix N N ℂ)⟫_ℝ

/-- Common unitary factors on both sides do not change the pairing. -/
theorem duet_mul (a b u v : Uni N) : duet (a * u * b) (a * v * b) = duet u v := by
  change ⟪(a : Matrix N N ℂ) * u * b,(a : Matrix N N ℂ) * v * b⟫_ℝ = ⟪(u : Matrix N N ℂ),v⟫_ℝ
  rw [inner_mul_right,Matrix.mul_assoc _ (b : Matrix N N ℂ),coe_mul_star,Matrix.mul_one,
    inner_mul_left,← Matrix.mul_assoc,star_mul_coe,Matrix.one_mul]

theorem duet_cont {X : Type*} [TopologicalSpace X] {f g : X → Uni N} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => duet (f x) (g x) :=
  (ofMat_cont.comp (continuous_subtypeVal.comp hf)).inner
    (ofMat_cont.comp (continuous_subtypeVal.comp hg))

theorem norm_ofMat (u : Uni N) : ‖ofMat (u : Matrix N N ℂ)‖ = √(Fintype.card N) := norm_uni u

end

/-! ## Tracks -/

section
variable [Extra] {G : Type} [Group G]

/-- The reflection of a transformed configuration. The gauge function is read at the mirrored
sites. -/
theorem reflect_regauge (k : (Axis → ℤ) → G) (x : Cell → G) : reflect (regauge k x) =
    regauge (fun v => k (Function.update v 0 (-(v 0)))) (reflect x) := by
  funext e
  have s (i : Axis) (hi : i ≠ 0) : Function.update e.1 0 (-(e.1 0)) + unit i =
      Function.update (e.1 + unit i) 0 (-((e.1 + unit i) 0)) := by
    rw [update_unit hi,time_unit hi]
  by_cases h : e.2 = 0
  · obtain ⟨v,i⟩ := e
    change i = 0 at h
    subst h
    have a : (WilsonVacuum.flip (v,(0:Axis))).1 + unit 0 = Function.update v 0 (-(v 0)) :=
      flip_time v
    have b : (WilsonVacuum.flip (v,(0:Axis))).1 =
        Function.update (v + unit 0) 0 (-((v + unit 0) 0)) := by
      funext j
      by_cases q : j = 0
      · subst q; simp [WilsonVacuum.flip,unit]; ring
      simp [WilsonVacuum.flip,unit,q]
    rw [regauge_apply]
    change (k (WilsonVacuum.flip (v,(0:Axis))).1 * x (WilsonVacuum.flip (v,(0:Axis))) *
      (k ((WilsonVacuum.flip (v,(0:Axis))).1 + unit 0))⁻¹)⁻¹ = k (Function.update v 0 (-(v 0))) *
        (x (WilsonVacuum.flip (v,(0:Axis))))⁻¹ * (k (Function.update (v + unit 0) 0
          (-((v + unit 0) 0))))⁻¹
    rw [← a,← b]
    group
  have f : WilsonVacuum.flip e = (Function.update e.1 0 (-(e.1 0)),e.2) := by
    simp only [WilsonVacuum.flip,ite_eq_right h]
  rw [regauge_apply]
  simp only [reflect,ite_eq_right h]
  rw [regauge_apply,f]
  dsimp only
  rw [s _ h]

variable {N : Type} [TopologicalSpace G] [Fintype N] [DecidableEq N]

/-- A unitary transport from the site q to the site q + m e_1. It is a function of the matrices of
finitely many links between these sites in the slices t+1, t+2, …. -/
structure Track (R : Colour G N) (t m : ℕ) (q : Axis → ℤ) (A : (Cell → G) → Uni N) : Prop where
  thru : ∃ s : Finset Cell, (∀ e ∈ s, t+1 ≤ e.1 0 ∧ InSlab 1 m e) ∧ Thru R s A
  gauge : ∀ k x, A (regauge k x) = up R (k q) * A x * (up R (k (q + m • unit 1)))⁻¹

/-- The product of n translates. -/
def tower (V : (Cell → G) → Uni N) (r : ℕ) : ℕ → (Cell → G) → Uni N
  | 0, _ => 1
  | n+1, x => V x * tower V r n (shift (ahead r) x)

omit [TopologicalSpace G] in
/-- In the axial gauge the products `stack` are the products of the translates. -/
theorem tower_quiet (V : (Cell → G) → Uni N) (r n : ℕ) (z : Cell → G) :
    stack (fun z => (V (quiet z) : Matrix N N ℂ)) r n z = tower V r n (quiet z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (V (quiet z) : Matrix N N ℂ) * stack _ r n (shift (ahead r) z) = _
    rw [ih]
    rfl

variable {R : Colour G N} {t r : ℕ} {q : Axis → ℤ} {V : (Cell → G) → Uni N}

/-- The product of n translates of a track is a track. -/
theorem Track.tower (k : Track R t r q V) (n : ℕ) :
    Track R t (n*r) q (WilsonThick.tower V r n) := by
  classical
  obtain ⟨⟨s,hs,ts⟩,g⟩ := k
  induction n with
  | zero =>
    refine ⟨⟨∅,by simp,continuous_const,fun _ _ _ => rfl⟩,fun k x => ?_⟩
    simp [WilsonThick.tower]
  | succ n ih =>
    obtain ⟨⟨s',hs',ts'⟩,g'⟩ := ih
    refine ⟨⟨s ∪ s'.image (moved (ahead r)),fun e he => ?_,?_,fun x y a => ?_⟩,fun k x => ?_⟩
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨a,b,c,d⟩ := hs e he
        have l : (r:ℤ) ≤ ((n+1)*r : ℕ) := by
          push_cast
          nlinarith only [Nat.cast_nonneg (α := ℤ) n,Nat.cast_nonneg (α := ℤ) r]
        exact ⟨a,b,c.trans l,fun z => (d z).trans_le l⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a,b,c,d⟩ := hs' i hi
      have e0 : (moved (ahead r) i).1 0 = i.1 0 := by
        change (i.1 + ahead r) 0 = _
        rw [Pi.add_apply,ahead_time,add_zero]
      have e1 : (moved (ahead r) i).1 1 = i.1 1 + r := by
        change (i.1 + ahead r) 1 = _
        rw [Pi.add_apply,ahead_side]
      have m : (((n+1)*r : ℕ) : ℤ) = (n*r : ℕ) + r := by push_cast; ring
      unfold InSlab
      rw [e0,e1,m]
      exact ⟨a,by omega,by omega,fun z => by have := d z; omega⟩
    · exact ts.cont.mul (ts'.cont.comp (shift_cont _))
    · change V x * _ = V y * _
      rw [ts.fiber x y fun e he => a e (Finset.mem_union_left _ he),
        ts'.fiber (shift (ahead r) x) (shift (ahead r) y) fun e he =>
          a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))]
    change V (regauge k x) * WilsonThick.tower V r n (shift (ahead r) (regauge k x)) =
      up R (k q) * (V x * WilsonThick.tower V r n (shift (ahead r) x)) * _
    have m : q + (n*r) • unit 1 + ahead r = q + ((n+1)*r) • unit 1 := by
      rw [add_assoc,← add_smul]
      congr 2
      ring
    rw [shift_regauge,g,g',m]
    group

end

/-! ## The energy of a track -/

section
variable [Extra] {G : Type} [Group G]

/-- The folded configuration is a reflected and translated one. -/
theorem quiet_fold (z : Cell → G) :
    shift (Pi.single 0 (-1)) (reflect (quiet z)) = quiet (fold z) := by
  funext e
  by_cases h : e.2 = 0
  · rw [quiet_time _ h]
    change (if e.2 = 0 then (quiet z (WilsonVacuum.flip (e.1 + Pi.single 0 (-1),e.2)))⁻¹
      else quiet z (WilsonVacuum.flip (e.1 + Pi.single 0 (-1),e.2))) = 1
    rw [ite_eq_left h,quiet_time z (e := WilsonVacuum.flip (e.1 + Pi.single 0 (-1),e.2)) h,inv_one]
  rw [quiet_space _ h]
  change (if e.2 = 0 then (quiet z (WilsonVacuum.flip (e.1 + Pi.single 0 (-1),e.2)))⁻¹
    else quiet z (WilsonVacuum.flip (e.1 + Pi.single 0 (-1),e.2))) = z (opp e)
  rw [ite_eq_right h,quiet_space z (e := WilsonVacuum.flip (e.1 + Pi.single 0 (-1),e.2)) h]
  refine congrArg z (Prod.ext (funext fun b => ?_) rfl)
  by_cases k : b = 0
  · subst k
    simp only [WilsonVacuum.flip,opp,ite_eq_right h,Function.update_self,Pi.add_apply,Pi.single_eq_same]
    ring
  simp [WilsonVacuum.flip,opp,k]

omit [Group G] in
/-- The exchange of the axes 0 and 1 maps steps along the axis 1 to steps along the axis 0. -/
theorem turn_ahead (n : ℕ) (z : Cell → G) :
    turn (swap 1) (shift (ahead n) z) = shift (n • unit 0) (turn (swap 1) z) := by
  have a := shift_turn 1 n z
  have e (i : Axis) : (Pi.single i (n:ℤ) : Axis → ℤ) = n • unit i := by
    funext b
    by_cases k : b = i
    · subst k; simp [unit]
    simp [unit,k]
  rw [e 1,e 0] at a
  change turn (swap 1) (shift (n • unit 1) z) = _
  rw [← a,turn_turn]

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **The energy of a track.** The pairing of a track of length m in the slices t+1, t+2, … with
its mirror image at x_0 = 1/2 is at most N exp(-σm)^(2t+1). -/
theorem _root_.Theory.WilsonVacuum.Limit.track_bound (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {t m : ℕ} (hm : 1 ≤ m) {q : Axis → ℤ}
    (q0 : q 0 = t+1) (q1 : q 1 = 0) {A : (Cell → G) → Uni N} (k : Track R t m q A) :
    ∫ z, duet (A (quiet (fold z))) (A (quiet z)) ∂P.map axial ≤
      Fintype.card N * Real.exp (-(tension R P * m))^(2*t+1) := by
  classical
  have := h.prob
  have ap : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  obtain ⟨T,rfl⟩ : ∃ T, m = T+1 := ⟨m-1,by omega⟩
  obtain ⟨⟨s,hs,ts⟩,g⟩ := k
  -- the track after a translation to the slice 0
  let a : Axis → ℤ := Pi.single 0 (-((t:ℤ)+1))
  let p : Axis → ℤ := q + a
  have p0 : p 0 = 0 := by simp [p,a,q0]
  have p1 : p 1 = 0 := by simp [p,a,q1,ap]
  let D (x : Cell → G) : Uni N := A (shift a x)
  have cD : Continuous D := ts.cont.comp (shift_cont a)
  have gD (k : (Axis → ℤ) → G) (x : Cell → G) :
      D (regauge k x) = up R (k p) * D x * (up R (k (p + (T+1) • unit 1)))⁻¹ := by
    have e : q + (T+1) • unit 1 + a = p + (T+1) • unit 1 := add_right_comm _ _ _
    change A (shift a (regauge k x)) = _
    rw [shift_regauge,g,e]
  -- the gauge invariant function behind the pairing
  let f (x : Cell → G) : ℝ := duet (D (reflect x)) (D (carry (2*t+1) x))
  have cf : Continuous f := duet_cont (cD.comp reflect_cont) (cD.comp (carry_cont _))
  have inv (k : (Axis → ℤ) → G) (x : Cell → G) : f (regauge k x) = f x := by
    have z (w : Axis → ℤ) (hw : w 0 = 0) : Function.update w 0 (-(w 0)) = w :=
      Function.update_eq_self_iff.mpr (by rw [hw,neg_zero])
    change duet (D (reflect (regauge k x))) (D (carry _ (regauge k x))) = _
    rw [reflect_regauge,carry_regauge,gD,gD,z p p0,z _ (by simp [p0,unit]),duet_mul]
  have left : ∫ x, f x ∂P = ∫ z, duet (A (quiet (fold z))) (A (quiet z)) ∂P.map axial := by
    have cq := quiet_cont (G := G)
    let b : Axis → ℤ := Pi.single 0 (-(t:ℤ))
    rw [← mean_real (h.translate b) cf,axial_mean (f := fun z => duet (A (quiet (fold z)))
      (A (quiet z))) (duet_cont (ts.cont.comp (cq.comp fold_cont)) (ts.cont.comp cq))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have i : f (shift b x) = f (shift b (axial x)) := by
      change _ = f (shift b (regauge (line x) x))
      rw [shift_regauge,inv]
    have hz := quiet_axial x
    have c : shift a (carry (2*t+1) (shift b (axial x))) = axial x := by
      funext e
      change carry (2*t+1) (shift b (axial x)) (e.1 + a,e.2) = _
      rw [carry_apply,path_shift,path_shift,path_time,path_time,one_mul,inv_one,mul_one]
      refine congrArg (axial x) (Prod.ext (funext fun j => ?_) rfl)
      change (e.1 + a + (2*t+1) • unit 0 + b) j = e.1 j
      by_cases l : j = 0
      · subst l; simp [a,b,unit]; ring
      simp [a,b,unit,l]
    have d : shift a (reflect (shift b (axial x))) = quiet (fold (axial x)) := by
      have e : a + Pi.single 0 (t:ℤ) = Pi.single 0 (-1) := by
        rw [← Pi.single_add]
        congr 1
        ring
      rw [← quiet_fold,hz,← shift_reflect,shift_shift,e]
    change f (shift b x) = duet (A (quiet (fold (axial x)))) (A (quiet (axial x)))
    rw [i,hz]
    change duet (A (shift a (reflect _))) (A (shift a (carry _ _))) = _
    rw [c,d]
  -- the same mean after the exchange of the axes 0 and 1
  let u : Axis → ℤ := p ∘ swap 1
  let v : Axis → ℤ := (p + (T+1) • unit 1) ∘ swap 1
  have w0 (w : Axis → ℤ) : (w ∘ swap 1) 0 = w 1 := by simp
  have w1 (w : Axis → ℤ) : (w ∘ swap 1) 1 = w 0 := by simp
  have u0 : u 0 = 0 := (w0 p).trans p1
  have u1 : u 1 = 0 := (w1 p).trans p0
  have v0 : v 0 = T+1 := (w0 _).trans (by simp [p1,unit])
  have v1 : v 1 = 0 := (w1 _).trans (by simp [p0,unit])
  have ct := turn_cont (A := ℤ) (G := G) (swap 1)
  let W : C(Cell → G,Frob N) :=
    ⟨fun z => ofMat (D (turn (swap 1) (quiet z)) : Matrix N N ℂ),
      ofMat_cont.comp (continuous_subtypeVal.comp (cD.comp (ct.comp quiet_cont)))⟩
  let j (e : Cell) : Cell := ((e.1 + a) ∘ swap 1,(swap 1).symm e.2)
  let S : Finset Cell := (s.filter (·.2 ≠ 1)).image j
  have hS : ∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 1 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1 := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨he,n⟩ := Finset.mem_filter.mp he
    obtain ⟨l,l0,l1,_⟩ := hs e he
    have a0 : (j e).1 1 = e.1 0 - (t+1) := (w1 (e.1 + a)).trans (by
      rw [Pi.add_apply]
      simp only [a,Pi.single_eq_same]
      ring)
    have a1 : (j e).1 0 = e.1 1 := (w0 (e.1 + a)).trans (by simp [a,ap])
    refine ⟨fun z => n ?_,by omega,by omega,by rw [a1]; exact_mod_cast l1⟩
    rw [← (swap 1).apply_symm_apply e.2]
    exact (congrArg (swap 1) z).trans (Equiv.swap_apply_left _ _)
  have tW : Thru R S W := by
    refine ⟨W.continuous,fun x y l => congrArg (fun B : Uni N => ofMat (B : Matrix N N ℂ))
      (ts.fiber _ _ fun e he => ?_)⟩
    change R.ρ (quiet x (j e)) = R.ρ (quiet y (j e))
    by_cases n : e.2 = 1
    · have z : (j e).2 = 0 := by
        change (swap 1 : Equiv.Perm Axis).symm e.2 = 0
        rw [n,swap_side]
      rw [quiet_time _ z,quiet_time _ z]
    have i : j e ∈ S := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,n⟩)
    rw [quiet_space _ (hS _ i).1,quiet_space _ (hS _ i).1]
    exact l _ i
  have right : ∫ x, f x ∂P = ∫ z, ⟪W (reflectAlong 1 z),sand (R.ρ (path 1 u (2*t+1) z))
      (R.ρ (path 1 v (2*t+1) z)) (W (shift (ahead (2*t+1)) z))⟫_ℝ ∂P.map axial := by
    refine (h.turned_mean cf inv).trans (integral_congr_ae ?_)
    filter_upwards [axial_quiet P] with z hz
    have r : reflect (turn (swap 1) z) = turn (swap 1) (reflectAlong 1 z) := by
      rw [← reflect_turn 1 z,turn_turn]
    have c : D (carry (2*t+1) (turn (swap 1) z)) = up R (path 1 u (2*t+1) z) *
        D (turn (swap 1) (shift (ahead (2*t+1)) z)) * (up R (path 1 v (2*t+1) z))⁻¹ := by
      rw [carry,gD,path_turn,path_turn,swap_time,turn_ahead]
    change duet (D (reflect _)) (D (carry _ _)) =
      ⟪ofMat (D (turn (swap 1) (quiet (reflectAlong 1 z))) : Matrix N N ℂ),
        ofMat (R.ρ (path 1 u (2*t+1) z) * (D (turn (swap 1) (quiet (shift _ z))) : Matrix N N ℂ) *
          (R.ρ (path 1 v (2*t+1) z))ᴴ)⟫_ℝ
    rw [quiet_along,quiet_shift,hz,r,c]
    rfl
  have key := h.half_decay hb small u0 u1 v0 v1 hS tW (2*t+1)
  have top : ∫ z, ⟪W (reflectAlong 1 z),W z⟫_ℝ ∂P.map axial ≤ Fintype.card N := by
    have i := pr_bound (P := P) (φ := W) (C := √(Fintype.card N)) fun z => (norm_ofMat _).le
    rwa [pr_apply,Real.sq_sqrt (Nat.cast_nonneg _)] at i
  rw [← left,right,mul_comm (Fintype.card N : ℝ)]
  exact key.trans (mul_le_mul_of_nonneg_left top (pow_nonneg (Real.exp_pos _).le _))

/-- **The products of a thick rail decay in the mean.** This is the form used by
`Limit.rails_slow`. -/
theorem _root_.Theory.WilsonVacuum.Limit.track_stack (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {t r : ℕ} (hr : 1 ≤ r) {q : Axis → ℤ}
    (q0 : q 0 = t+1) (q1 : q 1 = 0) {V : (Cell → G) → Uni N} (k : Track R t r q V) :
    ∀ᶠ n in atTop, ∫ z, ⟪ofMat (stack (fun z => (V (quiet z) : Matrix N N ℂ)) r (2*n) (fold z)),
      ofMat (stack (fun z => (V (quiet z) : Matrix N N ℂ)) r (2*n) z)⟫_ℝ ∂P.map axial ≤
        Fintype.card N * Real.exp (-(tension R P * ((2*t+1) * r : ℕ)))^(2*n) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have a := h.track_bound hb small (Nat.mul_pos (by omega) hr) q0 q1 (k.tower (2*n))
  simp only [tower_quiet]
  refine a.trans_eq ?_
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

end

end
end Theory.WilsonThick
