import math.WilsonDecay

/-!
# One step in time costs exp(-σR)

`Limit.decay` for a string along the axis 1 with static charges at the distance R = T+1
(`Limit.charged_decay`). The exchange of the axes 0 and 1 turns the string into the time
direction, where its own links are trivial in the axial gauge.
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G : Type} [Group G]

theorem shift_regauge' (a : Axis → ℤ) (h : (Axis → ℤ) → G) (x : Cell → G) :
    shift a (regauge h x) = regauge (fun v => h (v + a)) (shift a x) := by
  funext e
  simp only [shift,regauge_apply,add_right_comm]

theorem carry_regauge (n : ℕ) (h : (Axis → ℤ) → G) (x : Cell → G) :
    carry n (regauge h x) = regauge h (carry n x) := by
  rw [carry,carry,shift_regauge',regauge_regauge,regauge_regauge]
  congr 1
  funext v
  rw [path_regauge]
  group

theorem swap_side : (swap 1 : Equiv.Perm Axis).symm 1 = 0 := by simp

theorem swap_time : (swap 1 : Equiv.Perm Axis).symm 0 = 1 := by simp

theorem swap_other {a : Axis} (h0 : a ≠ 0) (h1 : a ≠ 1) : (swap 1 : Equiv.Perm Axis).symm a = a := by
  rw [Equiv.symm_swap]
  exact Equiv.swap_apply_of_ne_of_ne h0 h1

omit [Group G] in
theorem turn_shift (z : Cell → G) :
    turn (swap 1) (shift (ahead 1) z) = shift (1 • unit 0) (turn (swap 1) z) := by
  have a := shift_turn 1 1 z
  have e1 : (Pi.single 1 1 : Axis → ℤ) = ahead 1 := (one_smul ℕ _).symm
  have e0 : (Pi.single 0 1 : Axis → ℤ) = 1 • unit 0 := (one_smul ℕ _).symm
  rw [e1,e0] at a
  rw [← a,turn_turn]

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E : Finset Cell} {p q : Axis → ℤ} {A : (Cell → G) → Matrix N N ℂ}

omit [Nonempty N] in
/-- A gauge invariant mean in the axial gauge along the axis 1. -/
theorem _root_.Theory.WilsonVacuum.Limit.turned_mean (h : Limit R ν β P) {f : (Cell → G) → ℝ}
    (hf : Continuous f) (inv : ∀ g x, f (regauge g x) = f x) :
    ∫ x, f x ∂P = ∫ z, f (turn (swap 1) z) ∂P.map axial := by
  have ct := turn_cont (A := ℤ) (G := G) (swap 1)
  rw [← mean_real (h.turn (swap 1)) hf,
    axial_mean (f := fun z => f (turn (swap 1) z)) (hf.comp ct)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [axial,turn_regauge,inv]

/-- **One step in time costs at least the energy of a string between the charges.** -/
theorem _root_.Theory.WilsonVacuum.Limit.charged_decay (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (k : Charged R E p q A)
    (t : ∀ x y : Cell → G, (∀ e ∈ E, R.ρ (x e) = R.ρ (y e)) → A x = A y) {T : ℕ}
    (hE : ∀ e ∈ E, 0 ≤ e.1 1 ∧ e.1 1 ≤ T+1) (p1 : p 1 = 0) (q1 : q 1 = T+1) :
    corr P A 1 ≤ Real.exp (-(tension R P * (T+1 : ℕ))) * corr P A 0 := by
  classical
  have := h.prob
  have ap : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  have cA := k.cont
  have ct := turn_cont (A := ℤ) (G := G) (swap 1)
  have cc := carry_cont (G := G) 1
  let W : C(Cell → G,Frob N) :=
    ⟨fun z => ofMat (A (turn (swap 1) (quiet z))),ofMat_cont.comp (cA.comp (ct.comp quiet_cont))⟩
  let S : Finset Cell := (E.filter fun e => e.2 ≠ 1).image fun e => (e.1 ∘ swap 1,e.2)
  have hS : ∀ i ∈ S, i.2 ≠ 0 ∧ i.2 ≠ 1 ∧ i.1 1 = 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1 := fun i hi => by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨m,n⟩ := Finset.mem_filter.mp he
    have a := k.base e m
    have b := hE e m
    exact ⟨a.2,n,by simpa using a.1,by simpa using b.1,by simpa using b.2⟩
  have tW : Thru R S W := ⟨W.continuous,fun x y l => t _ _ fun e he => by
    change R.ρ (quiet x (e.1 ∘ swap 1,(swap 1).symm e.2)) =
      R.ρ (quiet y (e.1 ∘ swap 1,(swap 1).symm e.2))
    by_cases n : e.2 = 1
    · have z : (swap 1 : Equiv.Perm Axis).symm e.2 = 0 := by rw [n,swap_side]
      rw [quiet_time _ (e := (e.1 ∘ swap 1,_)) z,quiet_time _ (e := (e.1 ∘ swap 1,_)) z]
    have a := (k.base e he).2
    rw [swap_other a n,quiet_space _ (e := (e.1 ∘ swap 1,e.2)) a,
      quiet_space _ (e := (e.1 ∘ swap 1,e.2)) a]
    exact l _ (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,n⟩,rfl⟩)⟩
  have key := h.decay hb small (u := p ∘ swap 1) (v := q ∘ swap 1) (T := T)
    (by simpa using p1) (by simpa using k.start) (by simpa using q1) (by simpa using k.stop) hS tW
  have pair (g : (Axis → ℤ) → G) (x y : Cell → G) :
      ⟪A (regauge g x),A (regauge g y)⟫_ℝ = ⟪A x,A y⟫_ℝ := k.pair g x y
  have cA' : Continuous fun x => ofMat (A x) := ofMat_cont.comp cA
  have e0 : corr P A 0 = ∫ z, ‖W z‖^2 ∂P.map axial := by
    have f0 : Continuous fun x => ⟪ofMat (A (carry 0 x)),ofMat (A x)⟫_ℝ :=
      (cA'.comp (carry_cont 0)).inner cA'
    refine (h.turned_mean f0 fun g x => ?_).trans ?_
    · rw [carry_regauge]
      exact pair g _ _
    refine integral_congr_ae ?_
    filter_upwards [axial_quiet P] with z hz
    change _ = ‖ofMat (A (turn (swap 1) (quiet z)))‖^2
    rw [hz,carry_zero,real_inner_self_eq_norm_sq]
  have e1 : corr P A 1 = ∫ z, ⟪W z,sand (R.ρ (z (p ∘ swap 1,1))) (R.ρ (z (q ∘ swap 1,1)))
      (W (shift (ahead 1) z))⟫_ℝ ∂P.map axial := by
    have f1 : Continuous fun x => ⟪ofMat (A (carry 1 x)),ofMat (A x)⟫_ℝ :=
      (cA'.comp cc).inner cA'
    refine (h.turned_mean f1 fun g x => ?_).trans ?_
    · rw [carry_regauge]
      exact pair g _ _
    refine integral_congr_ae ?_
    filter_upwards [axial_quiet P] with z hz
    change _ = ⟪ofMat (A (turn (swap 1) (quiet z))),ofMat (R.ρ (z (p ∘ swap 1,1)) *
      A (turn (swap 1) (quiet (shift (ahead 1) z))) * (R.ρ (z (q ∘ swap 1,1)))ᴴ)⟫_ℝ
    rw [quiet_shift,hz,real_inner_comm,turn_shift,carry,k.gauge,path_one,path_one,R.unitary]
    have s (w : Axis → ℤ) : turn (swap 1) z (w,0) = z (w ∘ swap 1,1) := by
      change z (w ∘ swap 1,(swap 1).symm 0) = _
      rw [swap_time]
    rw [s,s]
  rw [e0,e1]
  exact key

end

end
end Theory.WilsonRail
