import math.WilsonThickRail

/-!
# Strings with thick ends

A string of length R has at least the energy σR, where σ is the string tension. This is known for
all observables with static charges at the ends, whose world lines are the links of the time axis
(`Limit.decay`). Here the ends move along thick transports: U is any unitary function of the
matrices of finitely many links outside the string at one end, and V the same at the other end.
The reflection of the slab which they cross maps them to their inverses. Then r steps still cost
at least the factor exp(-σRr) (`Limit.thick_decay`).
-/

set_option autoImplicit false

namespace Theory.WilsonThick
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonField Theory.WilsonTension
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames Theory.WilsonCharge
open Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]

/-- A transport from the site p to the site p + r e_1. It is a function of the unitary matrices of
finitely many links of the slab 0 ≤ x_1 ≤ r which satisfy `out`. -/
structure Rail (R : Colour G N) (r : ℕ) (p : Axis → ℤ) (out : Cell → Prop)
    (U : (Cell → G) → Uni N) : Prop where
  cont : Continuous U
  seen : ∀ x y, field R x = field R y → U x = U y
  slab : Needs (fun e => out e ∧ InSlab 1 r e) U
  gauge : ∀ k x, U (regauge k x) = up R (k p) * U x * (up R (k (p + r • unit 1)))⁻¹
  turn : ∀ x, U (turnSlab 1 r x) = (U x)⁻¹

/-- A string from the site p to the site q. It is a function of the unitary matrices of finitely
many links of the slice x_1 = 0 between the ends. -/
structure String (R : Colour G N) (T : ℕ) (p q : Axis → ℤ) (F : (Cell → G) → Matrix N N ℂ) :
    Prop where
  cont : Continuous F
  seen : ∀ x y, field R x = field R y → F x = F y
  slice : Needs (fun e => e.2 ≠ 1 ∧ e.1 1 = 0 ∧ InSlab 0 (T+1) e) F
  gauge : ∀ k x, F (regauge k x) =
    (up R (k p) : Matrix N N ℂ) * F x * (up R (k q) : Matrix N N ℂ)ᴴ

variable {R : Colour G N}

/-- A function of the matrices of all links which reads finitely many links is a function of the
matrices of these links. -/
theorem thru_needs {A : Type} [TopologicalSpace A] {f : (Cell → G) → A} {o : Cell → Prop}
    (hc : Continuous f) (hf : ∀ x y, field R x = field R y → f x = f y) (hn : Needs o f) :
    ∃ s : Finset Cell, (∀ e ∈ s, o e) ∧ Thru R s f := by
  classical
  obtain ⟨s,hs,k⟩ := hn
  refine ⟨s,hs,hc,fun x y l => ?_⟩
  let w : Cell → G := fun e => if e ∈ s then x e else y e
  refine (k x w fun e he => (ite_eq_left he).symm).trans (hf _ _ (funext fun e => Subtype.ext ?_))
  change R.ρ (w e) = R.ρ (y e)
  by_cases he : e ∈ s
  · rw [show w e = x e from ite_eq_left he]
    exact l e he
  rw [show w e = y e from ite_eq_right he]

/-- A rail in the slices T+1, T+2, … is a track. -/
theorem Rail.track {T r : ℕ} {q : Axis → ℤ} {V : (Cell → G) → Uni N}
    (k : Rail R r q (fun e => T+1 ≤ e.1 0) V) : Track R T r q V :=
  ⟨thru_needs k.cont k.seen k.slab,k.gauge⟩

/-- The mirror image of a rail in the slices 0, -1, … is a track in the slices 1, 2, …. -/
theorem Rail.mirror [IsTopologicalGroup G] {r : ℕ} {p : Axis → ℤ} (p0 : p 0 = 0)
    {U : (Cell → G) → Uni N} (k : Rail R r p (fun e => e.1 0 ≤ 0 ∧ (e.2 = 0 → e.1 0 < 0)) U) :
    Track R 0 r (p + unit 0) fun x => U (shift (Pi.single 0 (-1)) (reflect x)) := by
  classical
  have ap : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  obtain ⟨s,hs,ts⟩ := thru_needs k.cont k.seen k.slab
  let b : Axis → ℤ := Pi.single 0 (-1)
  let j (e : Cell) : Cell := WilsonVacuum.flip (e.1 + b,e.2)
  refine ⟨⟨s.image j,fun e he => ?_,ts.cont.comp ((shift_cont _).comp reflect_cont),
    fun x y l => ts.fiber _ _ fun e he => ?_⟩,fun g x => ?_⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨a,a'⟩,c,d,d'⟩ := hs i hi
    have j0 : (j i).1 0 = if i.2 = 0 then -(i.1 0) else 1 - i.1 0 := by
      simp only [j,WilsonVacuum.flip,b,Function.update_self,Pi.add_apply,Pi.single_eq_same]
      split_ifs <;> ring
    have j1 : (j i).1 1 = i.1 1 := by simp [j,WilsonVacuum.flip,b,ap]
    have j2 : (j i).2 = i.2 := rfl
    unfold InSlab
    rw [j0,j1,j2]
    refine ⟨?_,c,d,d'⟩
    split_ifs with n
    · have := a' n
      push_cast
      omega
    push_cast
    omega
  · have q := l (j e) (Finset.mem_image_of_mem _ he)
    change R.ρ (if e.2 = 0 then (x (j e))⁻¹ else x (j e)) =
      R.ρ (if e.2 = 0 then (y (j e))⁻¹ else y (j e))
    split_ifs
    · rw [R.unitary,R.unitary,q]
    exact q
  have m (v : Axis → ℤ) (hv : v 0 = 0) : Function.update (v + Pi.single 0 (-1)) 0
      (-((v + Pi.single 0 (-1) : Axis → ℤ) 0)) = v + unit 0 := by
    funext i
    by_cases l : i = 0
    · subst l; simp [hv,unit]
    simp [l,unit]
  have e : p + r • unit 1 + unit 0 = p + unit 0 + r • unit 1 := add_right_comm _ _ _
  rw [reflect_regauge,shift_regauge,k.gauge,m p p0,m _ (by simp [p0,unit]),e]

omit [Extra] in
/-- Unitary factors on both sides do not change the inner product. -/
theorem inner_uni (a b : Uni N) (X Y : Matrix N N ℂ) :
    ⟪(a : Matrix N N ℂ) * X * (b : Matrix N N ℂ)ᴴ,(a : Matrix N N ℂ) * Y * (b : Matrix N N ℂ)ᴴ⟫_ℝ =
      ⟪X,Y⟫_ℝ := by
  rw [inner_mul_right,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc _ (b : Matrix N N ℂ)ᴴ,
    star_mul_coe,Matrix.mul_one,inner_mul_left,← Matrix.mul_assoc,star_mul_coe,Matrix.one_mul]

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The transport of a matrix by U on the left and by V on the right, in the axial gauge. -/
def band {U V : (Cell → G) → Uni N} (hU : Continuous U) (hV : Continuous V) :
    C(Cell → G,Frob N →L[ℝ] Frob N) :=
  ⟨fun z => sand (U (quiet z) : Matrix N N ℂ) (V (quiet z)),
    sand_cont (continuous_subtypeVal.comp (hU.comp quiet_cont))
      (continuous_subtypeVal.comp (hV.comp quiet_cont))⟩

/-- A string in the axial gauge. -/
def strand {F : (Cell → G) → Matrix N N ℂ} (hF : Continuous F) : C(Cell → G,Frob N) :=
  ⟨fun z => ofMat (F (quiet z)),ofMat_cont.comp (hF.comp quiet_cont)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- In the axial gauge only the links which are not in the direction of the axis 0 matter. -/
theorem quiet_agree {x y : Cell → G} {e : Cell} (k : e.2 ≠ 0 → x e = y e) :
    quiet x e = quiet y e := by
  by_cases n : e.2 = 0
  · rw [quiet_time _ n,quiet_time _ n]
  rw [quiet_space _ n,quiet_space _ n,k n]

section
variable {T r : ℕ} {p q : Axis → ℤ} {U V : (Cell → G) → Uni N}
  (hU : Rail R r p (fun e => e.1 0 ≤ 0 ∧ (e.2 = 0 → e.1 0 < 0)) U)
  (hV : Rail R r q (fun e => T+1 ≤ e.1 0) V)
include hU hV

omit [Nonempty N] in
omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The transport depends on the half space x_1 ≥ 0. -/
theorem band_ahead : Ahead (band hU.cont hV.cont) := by
  classical
  obtain ⟨s,hs,ks⟩ := hU.slab
  obtain ⟨t,ht,kt⟩ := hV.slab
  refine ⟨s ∪ t,fun e he => ?_,fun x y k => ?_⟩
  · rcases Finset.mem_union.mp he with he | he
    · exact (hs e he).2.1
    exact (ht e he).2.1
  change sand (U (quiet x) : Matrix N N ℂ) (V (quiet x)) = sand (U (quiet y)) (V (quiet y))
  rw [ks _ (quiet y) fun e he => quiet_agree fun _ => k e (Finset.mem_union_left _ he),
    kt _ (quiet y) fun e he => quiet_agree fun _ => k e (Finset.mem_union_right _ he)]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
/-- The reflection of the slab maps the transport to its adjoint. -/
theorem band_faces : Faces r (band hU.cont hV.cont) (band hU.cont hV.cont) := fun z X Y => by
  change ⟪sand (U (quiet (reflectAlong 1 (shift _ z))) : Matrix N N ℂ)
    (V (quiet (reflectAlong 1 (shift _ z)))) X,Y⟫_ℝ = ⟪X,sand (U (quiet z)) (V (quiet z)) Y⟫_ℝ
  have a : U (quiet (reflectAlong 1 (shift (ahead r) z))) = (U (quiet z))⁻¹ := by
    rw [quiet_along,quiet_shift]
    exact hU.turn _
  have b : V (quiet (reflectAlong 1 (shift (ahead r) z))) = (V (quiet z))⁻¹ := by
    rw [quiet_along,quiet_shift]
    exact hV.turn _
  rw [a,b,coe_inv,coe_inv,sand_adjoint,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
/-- The transport does not depend on the slices between the rails. -/
theorem band_calm {t : ℤ} (t1 : 1 ≤ t) (t2 : t ≤ T) : Calm (band hU.cont hV.cont) t := by
  obtain ⟨s,hs,ks⟩ := hU.slab
  obtain ⟨s',hs',ks'⟩ := hV.slab
  refine fun z i g hi n => ?_
  change sand (U (quiet (Function.update z i g)) : Matrix N N ℂ)
    (V (quiet (Function.update z i g))) = sand (U (quiet z)) (V (quiet z))
  rw [quiet_update z n g,ks _ (quiet z) fun e he => Function.update_of_ne (fun k : e = i => by
      have := (hs e he).1.1
      rw [k] at this
      omega) _ _,
    ks' _ (quiet z) fun e he => Function.update_of_ne (fun k : e = i => by
      have := (hs' e he).1
      rw [k] at this
      omega) _ _]

omit hV in
omit [Nonempty N] in
omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The mirror image of the rail U depends on the slices 1, 2, …. -/
theorem late_left : Late fun z => (U (quiet (fold z)) : Matrix N N ℂ) := by
  classical
  obtain ⟨s,hs,ks⟩ := hU.slab
  refine ⟨(s.filter (·.2 ≠ 0)).image opp,fun e he => ?_,fun x y k => ?_⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi,n⟩ := Finset.mem_filter.mp hi
    have := (hs i hi).1.1
    exact ⟨n,by rw [opp_time]; omega⟩
  refine congrArg (Subtype.val (p := _)) (ks _ _ fun e he => quiet_agree fun n => ?_)
  exact k _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,n⟩))

omit hU in
omit [Nonempty N] in
omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The rail V depends on the slices 1, 2, …. -/
theorem late_right : Late fun z => (V (quiet z) : Matrix N N ℂ) := by
  classical
  obtain ⟨s,hs,ks⟩ := hV.slab
  refine ⟨s.filter (·.2 ≠ 0),fun e he => ?_,fun x y k => ?_⟩
  · obtain ⟨he,n⟩ := Finset.mem_filter.mp he
    have := (hs e he).1
    exact ⟨n,by omega⟩
  refine congrArg (Subtype.val (p := _)) (ks _ _ fun e he => quiet_agree fun n => ?_)
  exact k _ (Finset.mem_filter.mpr ⟨he,n⟩)

/-- **All functions between two thick rails are slow.** -/
theorem _root_.Theory.WilsonVacuum.Limit.thick_slow [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (hr : 1 ≤ r) (p0 : p 0 = 0)
    (p1 : p 1 = 0) (q0 : q 0 = T+1) (q1 : q 1 = 0) {S : Finset Cell}
    (hS : ∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1) {W : C(Cell → G,Frob N)}
    (tW : Thru R S W) : Slow (pr P (Frob N)) (Half (Frob N)) (trans (band hU.cont hV.cont) r)
      (Real.exp (-(tension R P * ((T+1) * r : ℕ)))) W := by
  have ap : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  have n0 : 0 ≤ (Fintype.card N : ℝ) := Nat.cast_nonneg _
  have p2 : (p + unit 0) 0 = ((0:ℕ):ℤ) + 1 := by simp [p0,unit]
  have p3 : (p + unit 0) 1 = 0 := by simp [p1,unit,ap]
  have a := h.track_stack hb small hr p2 p3 (hU.mirror p0)
  have b := h.track_stack hb small hr q0 q1 hV.track
  simp only [quiet_fold] at a
  refine h.rails_slow hb hr (A := fun z => (U (quiet z) : Matrix N N ℂ))
    (B := fun z => (V (quiet z) : Matrix N N ℂ))
    (continuous_subtypeVal.comp (hU.cont.comp quiet_cont))
    (continuous_subtypeVal.comp (hV.cont.comp quiet_cont)) (late_left hU) (late_right hV)
    (fun z => rfl) (band_ahead hU hV) (band_faces hU hV) (fun t => band_calm hU hV) n0 a b ?_ hS tW
  rw [← Real.exp_add,sq,← Real.exp_add]
  congr 1
  push_cast
  ring

end

section
variable {T : ℕ} {p q : Axis → ℤ} {F : (Cell → G) → Matrix N N ℂ} (hF : String R T p q F)
include hF

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
/-- In the axial gauge a string is a function of the matrices of finitely many links of the slice
x_1 = 0 between the rails. -/
theorem strand_thru : ∃ S : Finset Cell, (∀ i ∈ S, i.2 ≠ 0 ∧ i.2 ≠ 1 ∧ i.1 1 = 0 ∧ 0 ≤ i.1 0 ∧
    i.1 0 ≤ T+1) ∧ Thru R S (strand hF.cont) := by
  classical
  obtain ⟨s,hs,ts⟩ := thru_needs hF.cont hF.seen hF.slice
  refine ⟨s.filter (·.2 ≠ 0),fun i hi => ?_,(strand hF.cont).continuous,
    fun x y l => congrArg ofMat (ts.fiber _ _ fun e he => ?_)⟩
  · obtain ⟨hi,n⟩ := Finset.mem_filter.mp hi
    obtain ⟨n1,z,a,b,_⟩ := hs i hi
    exact ⟨n,n1,z,a,by exact_mod_cast b⟩
  by_cases n : e.2 = 0
  · rw [quiet_time _ n,quiet_time _ n]
  rw [quiet_space _ n,quiet_space _ n]
  exact l e (Finset.mem_filter.mpr ⟨he,n⟩)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
/-- The reflection of the axis 1 does not change a string. -/
theorem strand_fixed (z : Cell → G) : strand hF.cont (reflectAlong 1 z) = strand hF.cont z := by
  obtain ⟨S,hS,tS⟩ := strand_thru hF
  refine tS.sees _ _ fun e he => ?_
  obtain ⟨_,a,b,_⟩ := hS e he
  rw [mirror_apply,ite_eq_right a]
  refine congrArg z (Prod.ext ?_ rfl)
  exact Function.update_eq_self_iff.mpr (by rw [ite_eq_right a,b,neg_zero])

omit [Nonempty N] in
/-- The mean of ‖F‖² in the axial gauge. -/
theorem strand_mean : ∫ x, ‖F x‖^2 ∂P =
    ∫ z, ⟪strand hF.cont (reflectAlong 1 z),strand hF.cont z⟫_ℝ ∂P.map axial := by
  have cf : Continuous fun x => ‖F x‖^2 := hF.cont.norm.pow 2
  have inv (x : Cell → G) : ‖F x‖^2 = ‖F (axial x)‖^2 := by
    rw [axial,hF.gauge,norm_mul_star,norm_uni_mul]
  refine (integral_congr_ae (Eventually.of_forall inv)).trans ?_
  refine (axial_mean cf).symm.trans (integral_congr_ae ?_)
  filter_upwards [axial_quiet P] with z hz
  rw [strand_fixed hF,real_inner_self_eq_norm_sq]
  change _ = ‖F (quiet z)‖^2
  rw [hz]

end

/-! ## The pairing of a string with its transported copy -/

omit [Nonempty N] in
omit [Extra] in
/-- The gauge factors at the moved ends cancel. -/
theorem move_through (a a' c c' u v : Uni N) (X : Matrix N N ℂ) :
    ((a * u * a'⁻¹ : Uni N) : Matrix N N ℂ) * ((a' : Matrix N N ℂ) * X * (c' : Matrix N N ℂ)ᴴ) *
      ((c * v * c'⁻¹ : Uni N) : Matrix N N ℂ)ᴴ =
        (a : Matrix N N ℂ) * ((u : Matrix N N ℂ) * X * (v : Matrix N N ℂ)ᴴ) *
          (c : Matrix N N ℂ)ᴴ := by
  have e (a b c : Uni N) : ((a * b * c⁻¹ : Uni N) : Matrix N N ℂ) =
      (a : Matrix N N ℂ) * b * (c : Matrix N N ℂ)ᴴ := rfl
  rw [e,e,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc _ = (a : Matrix N N ℂ) * u * ((a' : Matrix N N ℂ)ᴴ * a') * X *
        ((c' : Matrix N N ℂ)ᴴ * c') * (v : Matrix N N ℂ)ᴴ * (c : Matrix N N ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [star_mul_coe,star_mul_coe,Matrix.mul_one,Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- The inner product of F with U F^{(r)} V*. -/
def meet (F : (Cell → G) → Matrix N N ℂ) (U V : (Cell → G) → Uni N) (r : ℕ) (x : Cell → G) : ℝ :=
  ⟪F x,(U x : Matrix N N ℂ) * F (shift (r • unit 1) x) * (V x : Matrix N N ℂ)ᴴ⟫_ℝ

section
variable {T r : ℕ} {p q : Axis → ℤ} {o o' : Cell → Prop} {U V : (Cell → G) → Uni N}
  {F : (Cell → G) → Matrix N N ℂ} (hU : Rail R r p o U) (hV : Rail R r q o' V)
  (hF : String R T p q F)
include hU hV hF

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
/-- The pairing does not depend on the gauge. -/
theorem meet_regauge (k : (Axis → ℤ) → G) (x : Cell → G) :
    meet F U V r (regauge k x) = meet F U V r x := by
  unfold meet
  rw [shift_regauge,hF.gauge,hF.gauge,hU.gauge,hV.gauge,move_through,inner_uni]

omit [Nonempty N] in
/-- The mean of the pairing in the axial gauge. -/
theorem meet_mean : ∫ x, meet F U V r x ∂P = ∫ z, ⟪strand hF.cont (reflectAlong 1 z),
    trans (band hU.cont hV.cont) r (strand hF.cont) z⟫_ℝ ∂P.map axial := by
  have cf : Continuous (meet F U V r) :=
    hF.cont.inner (((continuous_subtypeVal.comp hU.cont).mul (hF.cont.comp (shift_cont _))).mul
      (continuous_subtypeVal.comp hV.cont).matrix_conjTranspose)
  have inv (x : Cell → G) : meet F U V r x = meet F U V r (axial x) :=
    (meet_regauge hU hV hF _ x).symm
  refine (integral_congr_ae (Eventually.of_forall inv)).trans ?_
  refine (axial_mean cf).symm.trans (integral_congr_ae ?_)
  filter_upwards [axial_quiet P] with z hz
  rw [strand_fixed hF]
  change _ = ⟪F (quiet z),(U (quiet z) : Matrix N N ℂ) * F (quiet (shift _ z)) *
    (V (quiet z) : Matrix N N ℂ)ᴴ⟫_ℝ
  rw [quiet_shift,hz]
  rfl

end

/-- **The energy of a string with thick ends.** -/
theorem _root_.Theory.WilsonVacuum.Limit.thick_decay (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {T r : ℕ} (hr : 1 ≤ r) {p q : Axis → ℤ}
    (p0 : p 0 = 0) (p1 : p 1 = 0) (q0 : q 0 = T+1) (q1 : q 1 = 0) {U V : (Cell → G) → Uni N}
    (hU : Rail R r p (fun e => e.1 0 ≤ 0 ∧ (e.2 = 0 → e.1 0 < 0)) U)
    (hV : Rail R r q (fun e => T+1 ≤ e.1 0) V) {F : (Cell → G) → Matrix N N ℂ}
    (hF : String R T p q F) :
    ∫ x, (Matrix.trace ((F x)ᴴ * ((U x : Matrix N N ℂ) * F (shift (r • unit 1) x) *
      (V x : Matrix N N ℂ)ᴴ))).re ∂P ≤
        Real.exp (-(tension R P * ((T+1) * r : ℕ))) * ∫ x, ‖F x‖^2 ∂P := by
  have := h.prob
  obtain ⟨S,hS,tS⟩ := strand_thru hF
  have slow := h.thick_slow hU hV hb small hr p0 p1 q0 q1
    (fun i hi => ⟨(hS i hi).1,(hS i hi).2.2.2⟩) tS
  have key := slow.steps (h.frame (band_ahead hU hV) (band_faces hU hV))
    ⟨S,fun i hi => (hS i hi).2.2.1.ge,tS.sees⟩ (Real.exp_pos _).le 1
  rw [pow_one,pow_one,pr_apply,pr_apply,← meet_mean hU hV hF,← strand_mean hF] at key
  exact key

end

end
end Theory.WilsonThick
