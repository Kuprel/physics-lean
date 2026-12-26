import math.WilsonTwoDecay
import math.WilsonStrict

/-!
# Two screened charges

A screen B is a local observable of the slice at time 0 with one static charge of S at the origin
(`Screen`). It is a charge whose field has been screened by the gluons. Put B at the origin and
its mirror image at the distance D (`dipole`). The product has the charges of S at both points,
but no string between them. By reflection positivity in the plane halfway between them the
correlation of the pair with itself one step later is at least c > 0, where c does not depend on D
(`Screen.floor`). The string decay of `math.WilsonTwoDecay` turns this into a lower bound for the
Wilson loops of S with the side 2D-1 (`Screen.wide`).
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## The mirror image at the distance D -/

section
variable [Extra] {G : Type} [Group G]

/-- The configuration seen from the site at the distance D on the axis 1, looking back. -/
def beyond (D : ℕ) (x : Cell → G) : Cell → G := reflectAlong 1 (shift (ahead D) x)

/-- The link which is read by the mirror image. -/
def across (D : ℕ) (e : Cell) : Cell := moved (ahead D) (facing e)

theorem beyond_apply (D : ℕ) (x : Cell → G) (e : Cell) :
    beyond D x e = if e.2 = 1 then (x (across D e))⁻¹ else x (across D e) := by
  rw [beyond,mirror_apply]
  rfl

theorem across_time (D : ℕ) (e : Cell) : (across D e).1 0 = e.1 0 := by
  change ((facing e).1 + ahead D) 0 = _
  rw [Pi.add_apply,ahead_time,add_zero,facing_time]

theorem across_side (D : ℕ) (e : Cell) :
    (across D e).1 1 = (if e.2 = 1 then -(e.1 1) - 1 else -(e.1 1)) + D := by
  change ((facing e).1 + ahead D) 1 = _
  rw [Pi.add_apply,ahead_side,facing_side]

theorem beyond_local {D : ℕ} {E : Finset Cell} {x y : Cell → G}
    (h : ∀ i ∈ E.image (across D), x i = y i) : ∀ e ∈ E, beyond D x e = beyond D y e :=
  fun e he => by
    rw [beyond_apply,beyond_apply,h _ (Finset.mem_image_of_mem _ he)]

/-- The reflection of a site in the axis 1. -/
def turned (v : Axis → ℤ) : Axis → ℤ := Function.update v 1 (-(v 1))

theorem turned_unit {i : Axis} (h : i ≠ 1) (v : Axis → ℤ) :
    turned (v + unit i) = turned v + unit i := by
  funext b
  by_cases k : b = 1
  · subst k; simp [turned,unit,h.symm]
  simp [turned,k]

theorem turned_same (v : Axis → ℤ) : turned (v + unit 1) + unit 1 = turned v := by
  funext b
  by_cases k : b = 1
  · subst k; simp [turned,unit]
  simp [turned,k,unit]

theorem facing_site (e : Cell) :
    (facing e).1 = if e.2 = 1 then turned (e.1 + unit 1) else turned e.1 := by
  funext b
  by_cases k : b = 1
  · subst k
    rw [facing_side]
    split_ifs
    · simp [turned,unit]
      ring
    simp [turned]
  have f : (facing e).1 b = e.1 b := by simp [facing,k]
  rw [f]
  split_ifs <;> simp [turned,k,unit]

theorem mirror_regauge (g : (Axis → ℤ) → G) (x : Cell → G) :
    reflectAlong 1 (regauge g x) = regauge (fun v => g (turned v)) (reflectAlong 1 x) := by
  funext e
  have s := facing_site e
  rw [mirror_apply,regauge_apply,regauge_apply,mirror_apply]
  by_cases k : e.2 = 1
  · rw [ite_eq_left k] at s
    rw [ite_eq_left k,ite_eq_left k,s,show (facing e).2 = 1 from k,turned_same,k]
    group
  rw [ite_eq_right k] at s
  rw [ite_eq_right k,ite_eq_right k,s,show (facing e).2 = e.2 from rfl,turned_unit k]

theorem beyond_regauge (D : ℕ) (g : (Axis → ℤ) → G) (x : Cell → G) :
    beyond D (regauge g x) = regauge (fun v => g (turned v + ahead D)) (beyond D x) := by
  rw [beyond,shift_regauge,mirror_regauge]
  rfl

theorem mirror_shift {a : Axis → ℤ} (ha : a 1 = 0) (x : Cell → G) :
    reflectAlong 1 (shift a x) = shift a (reflectAlong 1 x) := by
  have s (e : Cell) : facing (e.1 + a,e.2) = ((facing e).1 + a,(facing e).2) := by
    refine Prod.ext (funext fun b => ?_) rfl
    by_cases k : b = 1
    · subst k
      change _ = (facing e).1 1 + a 1
      rw [facing_side,facing_side,ha,add_zero]
      change (if e.2 = 1 then -(e.1 1 + a 1) - 1 else -(e.1 1 + a 1)) = _
      rw [ha,add_zero]
    simp [facing,k]
  funext e
  rw [mirror_apply,shift,shift,mirror_apply,s]

theorem path_mirrored (v : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    path 0 v n (reflectAlong 1 x) = path 0 (turned v) n x := by
  have ap : (0 : Axis) ≠ 1 := Ne.symm WilsonMidplane.apart
  have z (n : ℕ) : (n • unit 0 : Axis → ℤ) 1 = 0 := tick_ne n WilsonMidplane.apart
  induction n with
  | zero => rfl
  | succ n ih =>
    have s : (facing (v + n • unit 0,(0:Axis))).1 = turned v + n • unit 0 := by
      rw [facing_site,ite_eq_right ap]
      funext b
      by_cases k : b = 1
      · subst k; simp only [turned,Function.update_self,Pi.add_apply,z,add_zero]
      simp [turned,k]
    rw [path,path,ih,mirror_apply,ite_eq_right ap,← s]
    rfl

/-- The mirror image of a later slice. -/
theorem beyond_carry (D n : ℕ) (x : Cell → G) : beyond D (carry n x) = carry n (beyond D x) := by
  have t : (n • unit 0 : Axis → ℤ) 1 = 0 := tick_ne n WilsonMidplane.apart
  rw [carry,beyond_regauge,carry]
  congr 1
  · funext v
    rw [beyond,path_mirrored,path_shift]
  rw [beyond,beyond,shift_shift,add_comm (ahead D),← shift_shift,mirror_shift t]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem beyond_cont (D : ℕ) : Continuous (beyond (G := G) D) :=
  (along_cont 1).comp (shift_cont _)

end

/-! ## Reflection positivity between the charges -/

section
variable [Extra] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] {R : Colour G N} {S : Colour G I}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

theorem _root_.Theory.WilsonVacuum.Limit.beyond_law (h : Limit R ν β P) (D : ℕ) :
    MeasurePreserving (beyond D) P P := (h.along_law 1).comp (h.translate _)

/-- A local observable and its mirror image at the distance 2m. -/
theorem _root_.Theory.WilsonVacuum.Limit.beyond_pos (h : Limit R ν β P) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {E : Finset Cell}
    {ψ : C(Cell → G,F)} (u : Sees E ψ) {m : ℕ} (hE : ∀ e ∈ E, e.1 1 + 1 ≤ m) :
    0 ≤ ∫ x, ⟪ψ (beyond (2*m) x),ψ x⟫_ℝ ∂P := by
  classical
  have hp := h.prob
  have cb := beyond_cont (G := G)
  have cr := along_cont (G := G) 1
  let b := stdOrthonormalBasis ℝ F
  let f (i) : C(Cell → G,ℝ) := ⟨fun y => ⟪ψ (beyond m y),b i⟫_ℝ,by
    have := cb m
    fun_prop⟩
  have t (i) : 0 ≤ ∫ y, f i (reflectAlong 1 y) * f i y ∂P := by
    refine h.along_positive 1 (s := E.image (across m)) (fun e he => ?_) fun x y k => ?_
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have := hE i hi
      rw [across_side]
      split_ifs <;> omega
    change ⟪ψ (beyond m x),b i⟫_ℝ = ⟪ψ (beyond m y),b i⟫_ℝ
    rw [u _ _ (beyond_local k)]
  have c : Continuous fun y => ⟪ψ (beyond m (reflectAlong 1 y)),ψ (beyond m y)⟫_ℝ := by
    have := cb m
    fun_prop
  have a : 0 ≤ ∫ y, ⟪ψ (beyond m (reflectAlong 1 y)),ψ (beyond m y)⟫_ℝ ∂P := by
    refine (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => t i).trans_eq ?_
    refine (integral_finsetSum (f := fun i y => f i (reflectAlong 1 y) * f i y) _ fun i _ =>
      cont_int (((f i).continuous.comp cr).mul (f i).continuous)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (real_inner_comm _ _)
  rw [← mean_real (h.translate (ahead m)) c] at a
  refine a.trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
  dsimp only
  have e1 : beyond m (reflectAlong 1 (shift (ahead m) x)) = x := by
    rw [beyond,shift_mirror,along_along]
  have e2 : beyond m (shift (ahead m) x) = beyond (2*m) x := by
    rw [beyond,shift_shift,← ahead_add,← two_mul]
    rfl
  rw [e1,e2,real_inner_comm]

/-- The mean of the pairing is at least the square of the mean of one component. -/
theorem _root_.Theory.WilsonVacuum.Limit.beyond_mean (h : Limit R ν β P) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {E : Finset Cell}
    {ψ : C(Cell → G,F)} (u : Sees E ψ) {m : ℕ} (hE : ∀ e ∈ E, e.1 1 + 1 ≤ m) (w : F) :
    (∫ x, ⟪w,ψ x⟫_ℝ ∂P)^2 ≤ ‖w‖^2 * ∫ x, ⟪ψ (beyond (2*m) x),ψ x⟫_ℝ ∂P := by
  have hp := h.prob
  have cb := beyond_cont (G := G) (2*m)
  set X := ∫ x, ⟪ψ (beyond (2*m) x),ψ x⟫_ℝ ∂P with hX
  set Y := ∫ x, ⟪w,ψ x⟫_ℝ ∂P with hY
  have key (t : ℝ) : 0 ≤ X - 2*t*Y + t^2*‖w‖^2 := by
    let φ : C(Cell → G,F) := ⟨fun x => ψ x - t • w,by fun_prop⟩
    have a := h.beyond_pos (ψ := φ) (fun x y k => by
      change ψ x - t • w = ψ y - t • w
      rw [u x y k]) hE
    refine a.trans_eq ?_
    have e (x : Cell → G) : ⟪φ (beyond (2*m) x),φ x⟫_ℝ = ⟪ψ (beyond (2*m) x),ψ x⟫_ℝ +
          (-t) * ⟪w,ψ (beyond (2*m) x)⟫_ℝ + ((-t) * ⟪w,ψ x⟫_ℝ + t^2*‖w‖^2) := by
      change ⟪ψ (beyond (2*m) x) - t • w,ψ x - t • w⟫_ℝ = _
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,real_inner_comm w,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
    simp only [e]
    have c1 : Continuous fun x => ⟪ψ (beyond (2*m) x),ψ x⟫_ℝ := by fun_prop
    have c2 : Continuous fun x => (-t) * ⟪w,ψ (beyond (2*m) x)⟫_ℝ := by fun_prop
    have c3 : Continuous fun x => (-t) * ⟪w,ψ x⟫_ℝ := by fun_prop
    rw [four (cont_int c1) (cont_int c2) (cont_int c3) (integrable_const _),integral_const_mul,
      integral_const_mul,mean_real (h.beyond_law (2*m)) (f := fun x => ⟪w,ψ x⟫_ℝ) (by fun_prop),
      integral_const,probReal_univ,one_smul,← hX,← hY]
    ring
  rcases eq_or_ne w 0 with z | z
  · have : Y = 0 := by simp [hY,z]
    rw [this,z]
    simp
  have w0 : 0 < ‖w‖^2 := pow_pos (norm_pos_iff.mpr z) 2
  have a := key (Y/‖w‖^2)
  have e : X - 2*(Y/‖w‖^2)*Y + (Y/‖w‖^2)^2*‖w‖^2 = X - Y^2/‖w‖^2 := by
    field_simp
    ring
  rw [e,sub_nonneg,div_le_iff₀ w0] at a
  linarith only [a]

/-! ## Screens -/

variable (R S) in
/-- **A screened charge.** A continuous function of the matrices ρ(x e) for finitely many spatial
links e at time 0, with one static charge of the representation S at the origin and no other
charge, which is not zero everywhere. -/
structure Screen (E : Finset Cell) (B : (Cell → G) → Matrix I I ℂ) : Prop where
  thru : Thru R E B
  base : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0 ∧ 0 ≤ e.1 1
  gauge : ∀ g x, B (regauge g x) = S.ρ (g 0) * B x
  live : ∃ x, B x ≠ 0

/-- The screened charge and its mirror image at the distance D. -/
def dipole (B : (Cell → G) → Matrix I I ℂ) (D : ℕ) (x : Cell → G) : Matrix I I ℂ :=
  B x * (B (beyond D x))ᴴ

variable {E : Finset Cell} {B : (Cell → G) → Matrix I I ℂ}

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem Screen.charged (s : Screen R S E B) (D : ℕ) :
    Charged S (E ∪ E.image (across D)) 0 (ahead D) (dipole B D) where
  cont := s.thru.cont.mul (s.thru.cont.comp (beyond_cont D)).matrix_conjTranspose
  base := fun e he => by
    rcases Finset.mem_union.mp he with he | he
    · exact ⟨(s.base e he).1,(s.base e he).2.1⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact ⟨(across_time D i).trans (s.base i hi).1,(s.base i hi).2.1⟩
  start := rfl
  stop := ahead_time D
  uses := fun x y k => by
    have a := s.thru.sees x y fun e he => k e (Finset.mem_union_left _ he)
    have b := s.thru.sees (beyond D x) (beyond D y)
      (beyond_local fun e he => k e (Finset.mem_union_right _ he))
    rw [dipole,dipole,a,b]
  gauge := fun g x => by
    have z : turned (0 : Axis → ℤ) + ahead D = ahead D := by
      have : turned (0 : Axis → ℤ) = 0 := by
        funext b
        by_cases k : b = 1
        · subst k; simp [turned]
        simp [turned,k]
      rw [this,zero_add]
    rw [dipole,dipole,beyond_regauge,s.gauge,s.gauge,z,Matrix.conjTranspose_mul,S.unitary]
    simp only [Matrix.mul_assoc]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem Screen.fiber (s : Screen R S E B) (D : ℕ) (x y : Cell → G)
    (k : ∀ e ∈ E ∪ E.image (across D), R.ρ (x e) = R.ρ (y e)) : dipole B D x = dipole B D y := by
  rw [dipole,dipole,s.thru.fiber x y fun e he => k e (Finset.mem_union_left _ he),
    s.thru.fiber (beyond D x) (beyond D y) fun e he => ?_]
  have a := k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (across D) he))
  rw [beyond_apply,beyond_apply]
  split_ifs
  · exact rho_inv R a
  exact a

omit [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
/-- The norm of the pair is bounded, uniformly in the distance. -/
theorem Screen.ceiling (s : Screen R S E B) (h : Limit R ν β P) :
    ∃ M : ℝ, 0 < M ∧ ∀ D, corr P (dipole B D) 0 ≤ M := by
  have hp := h.prob
  obtain ⟨C,hC⟩ := (isCompact_range s.thru.cont.norm).bddAbove
  have b (x : Cell → G) : ‖B x‖ ≤ max C 1 := (hC ⟨x,rfl⟩).trans (le_max_left _ _)
  have c1 : 0 < max C 1 := lt_max_of_lt_right one_pos
  refine ⟨(max C 1 * max C 1)^2,by positivity,fun D => ?_⟩
  have cd : Continuous (dipole B D) :=
    s.thru.cont.mul (s.thru.cont.comp (beyond_cont D)).matrix_conjTranspose
  have a (x : Cell → G) : ⟪dipole B D (carry 0 x),dipole B D x⟫_ℝ ≤ (max C 1 * max C 1)^2 := by
    rw [carry_zero,real_inner_self_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ((Matrix.frobenius_norm_mul _ _).trans ?_) 2
    rw [Matrix.frobenius_norm_conjTranspose]
    exact mul_le_mul (b _) (b _) (norm_nonneg _) c1.le
  have i : corr P (dipole B D) 0 ≤ ∫ _, (max C 1 * max C 1)^2 ∂P :=
    integral_mono (cont_int ((cd.comp (carry_cont 0)).inner cd)) (integrable_const _) a
  simpa using i

/-- **The pair does not feel the distance.** -/
theorem Screen.floor (s : Screen R S E B) (h : Limit R ν β P) {m : ℕ}
    (hE : ∀ e ∈ E, e.1 1 + 2 ≤ m) :
    corr P B 1 ^ 2 ≤ Fintype.card I * corr P (dipole B (2*m)) 1 := by
  classical
  have hp := h.prob
  have cc := carry_cont (G := G) 1
  have cB := s.thru.cont
  let Φ : C(Cell → G,Matrix I I ℂ) := ⟨fun x => (B (carry 1 x))ᴴ * B x,
    (cB.comp cc).matrix_conjTranspose.mul cB⟩
  have u : Sees (E ∪ reach E 1) Φ := fun x y k => by
    change (B (carry 1 x))ᴴ * B x = (B (carry 1 y))ᴴ * B y
    rw [s.thru.sees x y fun e he => k e (Finset.mem_union_left _ he),
      s.thru.sees _ _ fun e he => carry_local (fun i hi => k i (Finset.mem_union_right _ hi)) he]
  have hF : ∀ e ∈ E ∪ reach E 1, e.1 1 + 1 ≤ m := fun e he => by
    rcases Finset.mem_union.mp he with he | he
    · have := hE e he
      omega
    rw [reach,Finset.mem_union,Finset.mem_image,Finset.mem_biUnion] at he
    have z (n : ℕ) : (n • unit 0 : Axis → ℤ) 1 = 0 := tick_ne n WilsonMidplane.apart
    rcases he with ⟨i,hi,rfl⟩ | ⟨i,hi,he⟩
    · have := hE i hi
      change i.1 1 + (1 • unit 0 : Axis → ℤ) 1 + 1 ≤ _
      rw [z]
      omega
    have l := hE i hi
    rw [Finset.mem_biUnion] at he
    obtain ⟨k,_,he⟩ := he
    have w : (unit i.2 : Axis → ℤ) 1 ≤ 1 := by
      simp only [unit,Pi.single_apply]
      split_ifs <;> omega
    rw [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · change i.1 1 + (k • unit 0 : Axis → ℤ) 1 + 1 ≤ _
      rw [z]
      omega
    change i.1 1 + (unit i.2 : Axis → ℤ) 1 + (k • unit 0 : Axis → ℤ) 1 + 1 ≤ _
    rw [z]
    omega
  have a : (∫ x, ⟪(1 : Matrix I I ℂ),Φ x⟫_ℝ ∂P)^2 ≤
      ‖(1 : Matrix I I ℂ)‖^2 * ∫ x, ⟪Φ (beyond (2*m) x),Φ x⟫_ℝ ∂P :=
    h.beyond_mean u hF (1 : Matrix I I ℂ)
  have e1 : ∫ x, ⟪(1 : Matrix I I ℂ),Φ x⟫_ℝ ∂P = corr P B 1 :=
    integral_congr_ae (Eventually.of_forall fun x => by
      change (_ᴴ * ((B (carry 1 x))ᴴ * B x)).trace.re = ((B (carry 1 x))ᴴ * B x).trace.re
      rw [Matrix.conjTranspose_one,Matrix.one_mul])
  have e2 : ∫ x, ⟪Φ (beyond (2*m) x),Φ x⟫_ℝ ∂P = corr P (dipole B (2*m)) 1 :=
    integral_congr_ae (Eventually.of_forall fun x => by
      change (((B (carry 1 (beyond (2*m) x)))ᴴ * B (beyond (2*m) x))ᴴ *
        ((B (carry 1 x))ᴴ * B x)).trace.re = ((B (carry 1 x) *
          (B (beyond (2*m) (carry 1 x)))ᴴ)ᴴ * (B x * (B (beyond (2*m) x))ᴴ)).trace.re
      rw [beyond_carry]
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc])
  have e3 : ‖(1 : Matrix I I ℂ)‖^2 = Fintype.card I := by
    rw [← real_inner_self_eq_norm_sq]
    change ((1 : Matrix I I ℂ)ᴴ * 1).trace.re = _
    simp
  rwa [e1,e2,e3] at a

variable [Nonempty N] [Nonempty I]

/-- **Wilson loops of a screened charge do not decay faster than a fixed rate**, whatever their
width. -/
theorem Screen.wide (s : Screen R S E B) (h : Limit R ν β P) (hb : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ c K : ℝ, 0 ≤ c → 0 ≤ K →
      (∀ᶠ n in atTop, mean S P (2*(2*m+1)+1) (2*n) ≤ K * (c^2)^(2*n)) → κ ≤ c := by
  classical
  have n0 : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨x₀,nz⟩ := s.live
  have p := h.single_strict hb (fun e he => ⟨(s.base e he).1,(s.base e he).2.1⟩) s.thru s.gauge nz
  obtain ⟨M,M0,hM⟩ := s.ceiling h
  refine ⟨corr P B 1 ^ 2 / (Fintype.card I * M),by positivity,E.sup size + 2,
    fun m hm c K c0 K0 loops => ?_⟩
  have co (e : Cell) (he : e ∈ E) : e.1 1 + 2 ≤ m := by
    have a := coord_le e 1
    have b := Finset.le_sup (f := size) he
    omega
  have f := s.floor h (m := m+1) fun e he => by
    have := co e he
    push_cast
    omega
  have d := h.charge_decay hb (s.charged (2*(m+1))) (s.fiber _) (T := 2*m+1) (fun e he => ?_)
    rfl (by rw [ahead_side]; push_cast; ring) c0 K0 loops
  · rw [div_le_iff₀ (by positivity)]
    calc corr P B 1 ^ 2 ≤ Fintype.card I * corr P (dipole B (2*(m+1))) 1 := f
      _ ≤ Fintype.card I * (c * corr P (dipole B (2*(m+1))) 0) :=
        mul_le_mul_of_nonneg_left d n0.le
      _ ≤ Fintype.card I * (c * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) c0) n0.le
      _ = _ := by ring
  rcases Finset.mem_union.mp he with he | he
  · have := co e he
    have := (s.base e he).2.2
    push_cast
    omega
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have := co i hi
  have := (s.base i hi).2.2
  rw [across_side]
  push_cast
  split_ifs <;> omega

end

end
end Theory.WilsonScreening
