import math.WilsonLead
import math.WilsonDipole

/-!
# A string which carries another representation

Let S be a unitary representation of the gauge group G and Q one of G × G. The field `twin d x` has
the value (x(e), x(e+d)) at the link e. So a line of Q in this field is a pair of parallel lines
with the distance d (`path_twin`). For Q(g,h) = S'(g) it is one line of S'.

A handle W is a local function of one slice with matrix values, which changes the charge Q* at the
sites 0 and d into the charge S at the site e₁ (`Handle`). A line of Q with a handle at each end has
the charges of S (`strung`). So its correlations in time decay at least like those of a string of S
(`Handle.decay`).

Now consider two rails of Q along the axis 1 at the times 0 and T+1. The functions W* X, with a
handle W in the slice T+1 and with any function X of the slices 0, …, T+1, grow at most like
exp(-σ(T+1/2)n) under the transport along the rails if the loops of S are bounded by exp(-σ r t)
(`Handle.grow`). For the slices 0 and 1 this is `Limit.lead_seed`, since the coefficients of the
transport are pairings of the string with handles with its mirror image in time.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling
open Theory.WilsonRail hiding Half
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## Two identities for matrices -/

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem cancel_ends {A : Matrix I J ℂ} {L a a' b b' : Matrix J J ℂ} {C : Matrix J I ℂ}
    {p q : Matrix I I ℂ} (h1 : a' * a = 1) (h2 : b' * b = 1) :
    p * A * a' * (a * L * b') * (b * C * q) = p * (A * L * C) * q := by
  calc _ = p * A * (a' * a) * L * (b' * b) * C * q := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h1,h2,Matrix.mul_one,Matrix.mul_one]
      simp only [Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq J] in
theorem hook_trace (A B M : Matrix I J ℂ) (L K : Matrix J J ℂ) :
    ((Aᴴ * M)ᴴ * (L * (Bᴴ * M) * Kᴴ)).trace = ((M * K * Mᴴ)ᴴ * (A * L * Bᴴ)).trace := by
  have a := Matrix.trace_mul_comm (Mᴴ * (A * (L * Bᴴ))) (M * Kᴴ)
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] at a ⊢
  exact a

end

/-! ## Pairs of parallel lines -/

section
variable [Extra] {G : Type}

/-- The pair of the link e and the link e+d. -/
def twin (d : Axis → ℤ) (x : Cell → G) : Cell → G × G := fun e => (x e,shift d x e)

theorem twin_cont [TopologicalSpace G] (d : Axis → ℤ) : Continuous (twin (G := G) d) :=
  continuous_pi fun e => (continuous_apply e).prodMk ((continuous_apply e).comp (shift_cont d))

theorem twin_shift (d a : Axis → ℤ) (x : Cell → G) : twin d (shift a x) = shift a (twin d x) := by
  funext e
  refine Prod.ext rfl ?_
  change shift d (shift a x) e = shift a (shift d x) e
  rw [shift_shift,shift_shift,add_comm]

variable [Group G]

theorem path_twin (d : Axis → ℤ) (a : Axis) (v : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    path a v n (twin d x) = (path a v n x,path a (v+d) n x) := by
  rw [← path_shift]
  induction n with
  | zero => rfl
  | succ n ih => rw [path,ih]; rfl

theorem path_twist (d : Axis → ℤ) (a : Axis) (n : ℕ) (g : (Axis → ℤ) → G) (x : Cell → G) :
    path a 0 n (twin d (regauge g x)) =
      (g 0,g d) * path a 0 n (twin d x) * (g (n • unit a),g (d + n • unit a))⁻¹ := by
  rw [path_twin,path_twin,path_regauge,path_regauge,zero_add,zero_add]
  rfl

end

/-! ## Translations of charged observables -/

section
variable [Extra] {G I : Type} [Group G]

theorem carry_shift (a : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    carry n (shift a x) = shift a (carry n x) := by
  rw [carry,carry,shift_regauge,shift_shift,shift_shift,add_comm a]
  congr 1
  funext v
  exact path_shift _ _ _ _ _

variable [TopologicalSpace G] [Fintype I] [DecidableEq I] {S : Colour G I}
  {E : Finset Cell} {p q : Axis → ℤ} {A : (Cell → G) → Matrix I I ℂ}

theorem charged_shift (k : Charged S E p q A) {a : Axis → ℤ} (a0 : a 0 = 0) :
    Charged S (E.image (moved a)) (p+a) (q+a) fun x => A (shift a x) where
  cont := k.cont.comp (shift_cont a)
  base := fun e he => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_,(k.base i hi).2⟩
    change (i.1 + a) 0 = 0
    rw [Pi.add_apply,a0,add_zero,(k.base i hi).1]
  start := by rw [Pi.add_apply,a0,add_zero,k.start]
  stop := by rw [Pi.add_apply,a0,add_zero,k.stop]
  uses := fun x y l => k.uses _ _ fun e he => l _ (Finset.mem_image_of_mem _ he)
  gauge := fun g x => by rw [shift_regauge,k.gauge]

end

section
variable [Extra] {G N I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)}

theorem corr_shift (h : Limit R ν β P) {A : (Cell → G) → Matrix I I ℂ} (cA : Continuous A)
    (a : Axis → ℤ) (n : ℕ) : corr P (fun x => A (shift a x)) n = corr P A n := by
  have c : Continuous fun x => ⟪A (carry n x),A x⟫_ℝ :=
    (ofMat_cont.comp (cA.comp (carry_cont n))).inner (ofMat_cont.comp cA)
  refine Eq.trans ?_ (mean_real (h.translate a) c)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [carry_shift]

/-! ## Handles -/

/-- A local function of the slice 0 in the strip 0 ≤ x₁ ≤ 1 which changes the charge Q* at the
sites 0 and d into the charge S at the site e₁. -/
structure Handle (S : Colour G I) (Q : Colour (G × G) J) (d : Axis → ℤ) (E : Finset Cell)
    (W : (Cell → G) → Matrix I J ℂ) : Prop where
  time : d 0 = 0
  side : d 1 = 0
  cont : Continuous W
  base : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0
  strip : ∀ e ∈ E, 0 ≤ e.1 1 ∧ e.1 1 ≤ 1 ∧ (e.2 = 1 → e.1 1 = 0)
  uses : ∀ x y : Cell → G, (∀ e ∈ E, x e = y e) → W x = W y
  gauge : ∀ g x, W (regauge g x) = S.ρ (g (unit 1)) * W x * Q.ρ (g 0,g d)⁻¹

/-- The line of Q with m links and a handle at each end. -/
def strung (Q : Colour (G × G) J) (d : Axis → ℤ) (W : (Cell → G) → Matrix I J ℂ) (m : ℕ)
    (x : Cell → G) : Matrix I I ℂ :=
  W (reflectAlong 1 x) * Q.ρ (path 1 0 m (twin d x)) * (W (shift (ahead m) x))ᴴ

/-- The links of the line and of its handles. -/
def lace (d : Axis → ℤ) (E : Finset Cell) (m : ℕ) : Finset Cell :=
  E.image facing ∪ ((Finset.range m).image (fun k => (k • unit 1,(1:Axis))) ∪
    (Finset.range m).image (fun k => (d + k • unit 1,(1:Axis)))) ∪ E.image (moved (ahead m))

variable {S : Colour G I} {Q : Colour (G × G) J} {d : Axis → ℤ} {E : Finset Cell}
  {W : (Cell → G) → Matrix I J ℂ}

theorem turned_one : turned (unit 1) = -unit 1 := by
  funext b
  by_cases k : b = 1
  · subst k; simp [turned,unit]
  simp [turned,unit,k]

theorem turned_side {d : Axis → ℤ} (h : d 1 = 0) : turned d = d := by
  funext b
  by_cases k : b = 1
  · subst k; simp [turned,h]
  simp [turned,k]

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- **A line of Q with handles has the charges of S at its ends.** -/
theorem Handle.charged (w : Handle S Q d E W) (m : ℕ) :
    Charged S (lace d E m) (-unit 1) (unit 1 + ahead m) (strung Q d W m) where
  cont := by
    have cr := along_cont (G := G) 1
    have cs := shift_cont (G := G) (ahead m)
    exact ((w.cont.comp cr).matrix_mul (Q.cont.comp ((path_cont _ _ _).comp
      (twin_cont d)))).matrix_mul
      (w.cont.comp cs).matrix_conjTranspose
  base := fun e he => by
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
        exact ⟨(facing_time i).trans (w.base i hi).1,(w.base i hi).2⟩
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
        exact ⟨ahead_time k,axis10⟩
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      refine ⟨?_,axis10⟩
      change (d + ahead k) 0 = 0
      rw [Pi.add_apply,ahead_time,w.time,add_zero]
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_,(w.base i hi).2⟩
    change (i.1 + ahead m) 0 = 0
    rw [Pi.add_apply,ahead_time,(w.base i hi).1,add_zero]
  start := by simp [unit,axis10.symm]
  stop := by
    rw [Pi.add_apply,ahead_time]
    simp [unit,axis10.symm]
  uses := fun x y k => by
    have a : W (reflectAlong 1 x) = W (reflectAlong 1 y) := w.uses _ _ fun e he => by
      have l := k _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem facing he)))
      rw [mirror_apply,mirror_apply,l]
    have b : path 1 0 m (twin d x) = path 1 0 m (twin d y) := by
      rw [path_twin,path_twin,zero_add]
      refine Prod.ext (path_local fun j hj => ?_) (path_local fun j hj => ?_)
      · rw [zero_add]
        exact k _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem (fun k => (k • unit 1,(1:Axis))) (Finset.mem_range.mpr hj)))))
      exact k _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun k => (d + k • unit 1,(1:Axis))) (Finset.mem_range.mpr hj)))))
    have c : W (shift (ahead m) x) = W (shift (ahead m) y) := w.uses _ _ fun e he =>
      k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    rw [strung,strung,a,b,c]
  gauge := fun g x => by
    have o (g : G × G) : Q.ρ g⁻¹ * Q.ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    have l1 : W (reflectAlong 1 (regauge g x)) =
        S.ρ (g (-unit 1)) * W (reflectAlong 1 x) * Q.ρ (g 0,g d)⁻¹ := by
      rw [mirror_regauge,w.gauge,turned_one,turned_side rfl,turned_side w.side]
    have l3 : (W (shift (ahead m) (regauge g x)))ᴴ = Q.ρ (g (ahead m),g (d + ahead m)) *
        (W (shift (ahead m) x))ᴴ * S.ρ (g (unit 1 + ahead m))⁻¹ := by
      rw [shift_regauge,w.gauge,zero_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
        ← Q.unitary,← S.unitary,inv_inv,Matrix.mul_assoc]
    rw [strung,l1,path_twist,l3,map_mul,map_mul]
    exact cancel_ends (o _) (o _)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The strip of the line. -/
theorem Handle.lace_strip (w : Handle S Q d E W) {m : ℕ} {e : Cell} (he : e ∈ lace d E m) :
    -1 ≤ e.1 1 ∧ e.1 1 ≤ m+1 := by
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a,b,c⟩ := w.strip i hi
      rw [facing_side]
      split_ifs with q
      · have := c q
        omega
      omega
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
      have := Finset.mem_range.mp hk
      have l : (k • unit 1 : Axis → ℤ) 1 = k := ahead_side k
      dsimp only
      omega
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
    have := Finset.mem_range.mp hk
    have l : (d + k • unit 1 : Axis → ℤ) 1 = k := by
      change (d + ahead k) 1 = k
      rw [Pi.add_apply,ahead_side,w.side,zero_add]
    dsimp only
    omega
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a,b,_⟩ := w.strip i hi
  change -1 ≤ (i.1 + ahead m) 1 ∧ (i.1 + ahead m) 1 ≤ m+1
  rw [Pi.add_apply,ahead_side]
  omega

omit [Fintype N] [DecidableEq N] [DecidableEq I] [DecidableEq J] [Group G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Extra] in
/-- Continuous matrix functions on a compact space are bounded. -/
theorem matrix_bounded {X : Type} [TopologicalSpace X] [CompactSpace X] {f : X → Matrix I J ℂ}
    (hf : Continuous f) : ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  have c : Continuous fun x => ‖f x‖ := by
    have e : (fun x => ‖f x‖) = fun x => (∑ i, ∑ j, ‖f x i j‖^(2:ℝ))^(1/2:ℝ) :=
      funext fun x => Matrix.frobenius_norm_def _
    rw [e]
    refine Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hf.matrix_elem i j).norm.rpow_const fun _ => Or.inr (by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_range c).bddAbove
  exact ⟨max C 0,le_max_right _ _,fun x => (hC ⟨x,rfl⟩).trans (le_max_left _ _)⟩

variable [Nonempty N] [Nonempty I]

/-- **The correlations of a line of Q with handles decay like a string of S.** -/
theorem Handle.decay (w : Handle S Q d E W) (h : Limit R ν β P) (hb : 0 < β)
    (inj : Function.Injective R.ρ) {σ : ℝ} (s0 : 0 ≤ σ)
    (loops : ∀ r t : ℕ, mean S P r t ≤ Real.exp (-(σ*r*t))) :
    ∃ C, 0 ≤ C ∧ ∀ m T : ℕ,
      corr P (strung Q d W m) (2*T+1) ≤ C * Real.exp (-(σ*m*(2*T+1))) := by
  have hp := h.prob
  obtain ⟨c₁,p₁,b₁⟩ := matrix_bounded w.cont
  obtain ⟨c₂,p₂,b₂⟩ := matrix_bounded Q.cont
  refine ⟨(c₁*c₂*c₁)^2,sq_nonneg _,fun m T => ?_⟩
  have k := w.charged m
  have bound (x : Cell → G) : ‖strung Q d W m x‖ ≤ c₁*c₂*c₁ := by
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
    exact mul_le_mul ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (b₁ _) (b₂ _)
      (norm_nonneg _) p₁)) (b₁ _) (norm_nonneg _) (mul_nonneg p₁ p₂)
  have zero : corr P (strung Q d W m) 0 ≤ (c₁*c₂*c₁)^2 := by
    have c : Continuous fun x => ⟪strung Q d W m (carry 0 x),strung Q d W m x⟫_ℝ :=
      (ofMat_cont.comp (k.cont.comp (carry_cont 0))).inner (ofMat_cont.comp k.cont)
    refine (integral_mono (g := fun _ => (c₁*c₂*c₁)^2) (cont_int c) (integrable_const _)
      fun x => ?_).trans_eq (by simp)
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul (bound _) (bound _) (norm_nonneg _) (mul_nonneg (mul_nonneg p₁ p₂) p₁)
  let a : Axis → ℤ := unit 1
  have a0 : a 0 = 0 := by simp [a,unit,axis10.symm]
  have a1 : a 1 = 1 := by simp [a,unit]
  let c := Real.exp (-(σ*(2*m+3)/2))
  have key := h.string_power hb (charged_shift k a0) (fun x y l =>
      (charged_shift k a0).uses x y fun e he => inj (l e he)) (T := m+1) (c := c) (K := 1)
    (fun e he => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have := w.lace_strip hi
      change 0 ≤ (i.1 + a) 1 ∧ (i.1 + a) 1 ≤ ((m+1 : ℕ) : ℤ) + 1
      rw [Pi.add_apply,a1]
      push_cast
      omega)
    (by rw [Pi.add_apply,Pi.neg_apply]; exact neg_add_cancel _)
    (by
      rw [Pi.add_apply,Pi.add_apply,ahead_side]
      change a 1 + _ + a 1 = _
      rw [a1]
      push_cast
      ring) (Real.exp_pos _).le zero_le_one
    (Eventually.of_forall fun n => by
      refine (loops _ _).trans_eq ?_
      rw [one_mul,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring) (2*T+1)
  rw [corr_shift h k.cont,corr_shift h k.cont] at key
  refine key.trans ?_
  rw [mul_comm]
  refine mul_le_mul zero ?_ (pow_nonneg (Real.exp_pos _).le _) (sq_nonneg _)
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  have : 0 ≤ σ*(2*T+1) := by positivity
  nlinarith only [this]

end

/-! ## Two rails of Q -/

section
variable [Extra] {G J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype J] [DecidableEq J] (Q : Colour (G × G) J) (d : Axis → ℤ)

/-- The transport along the axis 1 with a rail of Q at the time T+1 and one at the time 0. -/
def rails (T : ℕ) : C(Cell → G,Frob J →L[ℝ] Frob J) :=
  ⟨fun z => sand (Q.ρ (twin d z ((T+1) • unit 0,1))) (Q.ρ (twin d z (0,1))),
    sand_cont (Q.cont.comp ((continuous_apply _).comp (twin_cont d)))
      (Q.cont.comp ((continuous_apply _).comp (twin_cont d)))⟩

omit [IsTopologicalGroup G] in
theorem rails_climb (T n : ℕ) (z : Cell → G) : climb (rails Q d T) 1 n z =
    sand (Q.ρ (path 1 ((T+1) • unit 0) n (twin d z))) (Q.ρ (path 1 0 n (twin d z))) := by
  have t : ∀ m (z : Cell → G), climb (rails Q d T) 1 m z = climb (fun z : Cell → G × G =>
      sand (Q.ρ (z ((T+1) • unit 0,1))) (Q.ρ (z (0,1)))) 1 m (twin d z) := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun z => by rw [climb,climb,ih,← twin_shift]; rfl
  have k := climb_sand (fun z : Cell → G × G => Q.ρ (z ((T+1) • unit 0,1)))
    (fun z => Q.ρ (z (0,1))) 1 n (twin d z)
  rw [stack_path,stack_path] at k
  exact (t n z).trans k

variable {d}

omit [IsTopologicalGroup G] in
theorem rails_ahead (d1 : d 1 = 0) (T : ℕ) : Ahead (rails (G := G) Q d T) := by
  have t : ((T+1) • unit 0 : Axis → ℤ) 1 = 0 := tick_ne _ axis10
  refine ⟨{((T+1) • unit 0,1),((T+1) • unit 0 + d,1),(0,1),(0 + d,1)},fun e he => ?_,
    fun x y k => ?_⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact t.ge
    · change 0 ≤ ((T+1) • unit 0 + d) 1
      rw [Pi.add_apply,t,d1,add_zero]
    · exact le_rfl
    change 0 ≤ (0 + d) 1
    rw [zero_add,d1]
  have a : twin d x ((T+1) • unit 0,1) = twin d y ((T+1) • unit 0,1) :=
    Prod.ext (k _ (by simp)) (k ((T+1) • unit 0 + d,1) (by simp))
  have b : twin d x (0,1) = twin d y (0,1) :=
    Prod.ext (k _ (by simp)) (k (0 + d,1) (by simp))
  change sand _ _ = sand _ _
  rw [a,b]

omit [IsTopologicalGroup G] in
theorem rails_faces (d1 : d 1 = 0) (T : ℕ) :
    Faces 1 (rails (G := G) Q d T) (rails (G := G) Q d T) := by
  have one (w : Axis → ℤ) (w1 : w 1 = 0) (z : Cell → G) :
      reflectAlong 1 (shift (WilsonRail.ahead 1) z) (w,1) = (z (w,1))⁻¹ := by
    rw [mirror_apply,ite_eq_left rfl]
    refine congrArg (fun e => (z e)⁻¹) (Prod.ext (funext fun b => ?_) rfl)
    by_cases k : b = 1
    · subst k; simp [facing,unit,w1]
    simp [facing,k,unit]
  have turned (w : Axis → ℤ) (w1 : w 1 = 0) (z : Cell → G) :
      Q.ρ (twin d (reflectAlong 1 (shift (WilsonRail.ahead 1) z)) (w,1)) =
        (Q.ρ (twin d z (w,1)))ᴴ := by
    rw [← Q.unitary]
    exact congrArg Q.ρ (Prod.ext (one w w1 z)
      (one (w+d) (by rw [Pi.add_apply,w1,d1,add_zero]) z))
  intro z X Y
  change ⟪sand (Q.ρ (twin d (reflectAlong 1 _) (_,1)))
      (Q.ρ (twin d (reflectAlong 1 _) (0,1))) X,Y⟫_ℝ =
    ⟪X,sand (Q.ρ (twin d z (_,1))) (Q.ρ (twin d z (0,1))) Y⟫_ℝ
  rw [turned _ (tick_ne _ axis10),turned 0 rfl,sand_adjoint,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

omit [IsTopologicalGroup G] in
theorem rails_calm (d0 : d 0 = 0) {T : ℕ} {t : ℤ} (t1 : 1 ≤ t) (t2 : t ≤ T) :
    Calm (rails (G := G) Q d T) t := by
  intro z i g hi _
  have a (w : Axis → ℤ) (hw : w 0 = 0 ∨ w 0 = T+1) : (w,(1:Axis)) ≠ i := fun k => by
    have : w 0 = i.1 0 := congrArg (fun e : Cell => e.1 0) k
    omega
  have c (w : Axis → ℤ) (hw : w 0 = 0 ∨ w 0 = T+1) :
      twin d (Function.update z i g) (w,1) = twin d z (w,1) :=
    Prod.ext (Function.update_of_ne (a w hw) _ _) (Function.update_of_ne (a (w+d)
      (by rwa [Pi.add_apply,d0,add_zero])) _ _)
  change sand (Q.ρ (twin d (Function.update z i g) (_,1)))
    (Q.ρ (twin d (Function.update z i g) (0,1))) = _
  rw [c _ (Or.inr (by rw [tick_self]; push_cast; rfl)),c _ (Or.inl rfl)]
  rfl

end

/-! ## The growth of handles times other functions -/

section
variable [Extra] {G N I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {S : Colour G I} {Q : Colour (G × G) J} {d : Axis → ℤ}
  {E : Finset Cell} {W : (Cell → G) → Matrix I J ℂ}

/-- The function W* M, with the handle W in the slice T+1 and a constant matrix M. -/
def hook (cW : Continuous W) (T : ℕ) (M : Matrix I J ℂ) : C(Cell → G,Frob J) :=
  ⟨fun z => ofMat ((W (shift ((T+1) • unit 0) z))ᴴ * M),
    ofMat_cont.comp ((cW.comp (shift_cont _)).matrix_conjTranspose.matrix_mul continuous_const)⟩

variable [Nonempty N] [Nonempty I]

theorem Handle.halves (w : Handle S Q d E W) (h : Limit R ν β P) (hb : 0 < β)
    (inj : Function.Injective R.ρ) {σ : ℝ} (s0 : 0 ≤ σ)
    (loops : ∀ r t : ℕ, mean S P r t ≤ Real.exp (-(σ*r*t))) (T : ℕ) (M : Matrix I J ℂ) :
    Halves P (rails Q d T) 1 (Real.exp (-(σ*(2*T+1)/2))) (hook w.cont T M) (Frob I) := by
  have hp := h.prob
  have cv := fold_cont (G := G)
  obtain ⟨C,C0,dec⟩ := w.decay h hb inj s0 loops
  obtain ⟨c₂,p₂,b₂⟩ := matrix_bounded Q.cont
  let D := (‖M‖*c₂*‖M‖)^2
  refine ⟨D+C,add_nonneg (sq_nonneg _) C0,Eventually.of_forall fun n => ?_⟩
  have k := w.charged (2*n)
  have cs : Continuous fun z : Cell → G =>
      ofMat (M * Q.ρ (path 1 (unit 0) (2*n) (twin d z)) * Mᴴ) :=
    ofMat_cont.comp ((continuous_const.matrix_mul (Q.cont.comp ((path_cont _ _ _).comp
      (twin_cont d)))).matrix_mul continuous_const)
  have ct : Continuous fun z : Cell → G =>
      ofMat (strung Q d W (2*n) (shift ((T+1) • unit 0) z)) :=
    ofMat_cont.comp (k.cont.comp (shift_cont _))
  have ls : Late fun z : Cell → G =>
      ofMat (M * Q.ρ (path 1 (unit 0) (2*n) (twin d z)) * Mᴴ) := by
    refine ⟨(Finset.range (2*n)).image (fun k => (unit 0 + k • unit 1,(1:Axis))) ∪
      (Finset.range (2*n)).image (fun k => (unit 0 + d + k • unit 1,(1:Axis))),fun e he => ?_,
      fun x y l => ?_⟩
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
        refine ⟨axis10,?_⟩
        change 1 ≤ (unit 0 + ahead j) 0
        rw [Pi.add_apply,ahead_time]
        simp [unit]
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
      refine ⟨axis10,?_⟩
      change 1 ≤ (unit 0 + d + ahead j) 0
      rw [Pi.add_apply,Pi.add_apply,ahead_time,w.time]
      simp [unit]
    have b : path 1 (unit 0) (2*n) (twin d x) = path 1 (unit 0) (2*n) (twin d y) := by
      rw [path_twin,path_twin]
      exact Prod.ext (path_local fun j hj => l _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun k => (unit 0 + k • unit 1,(1:Axis)))
          (Finset.mem_range.mpr hj)))) (path_local fun j hj => l _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun k => (unit 0 + d + k • unit 1,(1:Axis)))
          (Finset.mem_range.mpr hj))))
    dsimp only
    rw [b]
  have lt : Late fun z : Cell → G => ofMat (strung Q d W (2*n) (shift ((T+1) • unit 0) z)) := by
    refine ⟨(lace d E (2*n)).image (moved ((T+1) • unit 0)),fun e he => ?_,fun x y l => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      refine ⟨(k.base i hi).2,?_⟩
      change 1 ≤ (i.1 + (T+1) • unit 0) 0
      rw [Pi.add_apply,tick_self,(k.base i hi).1]
      push_cast
      omega
    exact congrArg ofMat (k.uses _ _ fun e he => l _ (Finset.mem_image_of_mem _ he))
  refine ⟨⟨_,cs⟩,⟨_,ct⟩,ls,lt,fun z => ?_,?_⟩
  · have u : path 1 (unit 0) (2*n) (twin d (fold z)) = path 1 0 (2*n) (twin d z) := by
      have f (c : Axis → ℤ) (c0 : c 0 = 0) :
          path 1 (unit 0 + c) (2*n) (fold z) = path 1 (0 + c) (2*n) z := by
        rw [path_fold 1 axis10]
        congr 1
        funext b
        by_cases q : b = 0
        · subst q; simp [unit,c0]
        simp [unit,q]
      have f0 := f 0 rfl
      rw [add_zero,add_zero] at f0
      rw [path_twin,path_twin,f0,f d w.time]
    rw [coef,rails_climb]
    change (((W (shift ((T+1) • unit 0) (reflectAlong 1 z)))ᴴ * M)ᴴ *
      (Q.ρ (path 1 ((T+1) • unit 0) (2*n) (twin d z)) *
        ((W (shift ((T+1) • unit 0) (shift (ahead (2*n*1)) z)))ᴴ * M) *
          (Q.ρ (path 1 0 (2*n) (twin d z)))ᴴ)).trace.re =
      ((M * Q.ρ (path 1 (unit 0) (2*n) (twin d (fold z))) * Mᴴ)ᴴ *
        (W (reflectAlong 1 (shift ((T+1) • unit 0) z)) *
          Q.ρ (path 1 0 (2*n) (twin d (shift ((T+1) • unit 0) z))) *
            (W (shift (ahead (2*n)) (shift ((T+1) • unit 0) z)))ᴴ)).trace.re
    rw [hook_trace,u,mirror_shift (tick_ne _ axis10),twin_shift,path_shift,zero_add,
      shift_shift,shift_shift,mul_one,add_comm (ahead (2*n))]
  have a0 := h.late_pos hb.le cs ls
  have b0 := h.late_pos hb.le ct lt
  have a : ∫ z, ⟪ofMat (M * Q.ρ (path 1 (unit 0) (2*n) (twin d (fold z))) * Mᴴ),
      ofMat (M * Q.ρ (path 1 (unit 0) (2*n) (twin d z)) * Mᴴ)⟫_ℝ ∂P.map axial ≤ D := by
    refine (integral_mono (g := fun _ => D) (whole_int _ ((cs.comp cv).inner cs))
      (integrable_const _) fun z => ?_).trans_eq (by simp)
    have b (g : G × G) : ‖M * Q.ρ g * Mᴴ‖ ≤ ‖M‖*c₂*‖M‖ := by
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      rw [Matrix.frobenius_norm_conjTranspose]
      exact mul_le_mul_of_nonneg_right ((Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (b₂ _) (norm_nonneg _))) (norm_nonneg _)
    refine (real_inner_le_norm _ _).trans ?_
    change ‖M * Q.ρ _ * Mᴴ‖ * ‖M * Q.ρ _ * Mᴴ‖ ≤ (‖M‖*c₂*‖M‖)^2
    rw [sq]
    exact mul_le_mul (b _) (b _) (norm_nonneg _) (by positivity)
  have b := (h.fold_corr k.cont (fun e he => (k.base e he).1) k.uses k.pair T T).trans_le
    ((congrArg (corr P (strung Q d W (2*n))) (show T+T+1 = 2*T+1 by ring)).trans_le (dec (2*n) T))
  refine (mul_le_mul a b b0 (sq_nonneg _)).trans ?_
  have e : Real.exp (-(σ*((2*n : ℕ):ℝ)*(2*T+1))) = (Real.exp (-(σ*(2*T+1)/2))^(2*n))^2 := by
    rw [← pow_mul,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e,mul_pow,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have D0 : 0 ≤ D := sq_nonneg _
  nlinarith only [D0,C0,mul_nonneg D0 C0,sq_nonneg D,sq_nonneg C]

omit [Fintype N] [DecidableEq N] [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N]
  [Nonempty I] in
/-- A handle times a matrix function is a sum of handles times real functions. -/
theorem hook_sum (cW : Continuous W) (T : ℕ) {X : (Cell → G) → Matrix I J ℂ} (cX : Continuous X)
    (ψ : C(Cell → G,Frob J)) (e : ∀ z, ψ z = ofMat ((W (shift ((T+1) • unit 0) z))ᴴ * X z)) :
    ψ = ∑ i, ∑ j, (lead (hook cW T (Matrix.single i j 1))
        ⟨fun z => (X z i j).re,Complex.continuous_re.comp (cX.matrix_elem i j)⟩ +
      lead (hook cW T (Matrix.single i j Complex.I))
        ⟨fun z => (X z i j).im,Complex.continuous_im.comp (cX.matrix_elem i j)⟩) := by
  ext z
  rw [e]
  simp only [FunLike.coe_sum,Finset.sum_apply,add_apply,lead_apply,
    ContinuousMap.coe_mk]
  have k : X z = ∑ i, ∑ j, ((X z i j).re • Matrix.single i j (1:ℂ) +
      (X z i j).im • Matrix.single i j Complex.I) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (X z)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single,Matrix.smul_single,← Matrix.single_add]
    congr 1
    simp [Complex.re_add_im]
  conv_lhs => rw [k]
  apply (LinearEquiv.refl ℝ (Matrix J J ℂ)).injective
  change toMat (ofMat _) = toMat _
  simp only [Matrix.mul_sum,Matrix.mul_add,Matrix.mul_smul,map_sum,map_add,map_smul]
  rfl

/-- **The growth of a handle times any function of the slices between the rails.** -/
theorem Handle.grow (w : Handle S Q d E W) (h : Limit R ν β P) (hb : 0 < β)
    (inj : Function.Injective R.ρ) {σ : ℝ} (s0 : 0 ≤ σ)
    (loops : ∀ r t : ℕ, mean S P r t ≤ Real.exp (-(σ*r*t))) (T : ℕ)
    [IsProbabilityMeasure P] {X : (Cell → G) → Matrix I J ℂ} (cX : Continuous X) {F : Finset Cell}
    (hF : ∀ i ∈ F, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1) (uX : Sees F X) (ψ : C(Cell → G,Frob J))
    (e : ∀ z, ψ z = ofMat ((W (shift ((T+1) • unit 0) z))ᴴ * X z)) :
    Slow (pr P (Frob J)) (WilsonRail.Half (Frob J)) (WilsonRail.trans (rails Q d T) 1)
      (Real.exp (-(σ*(2*T+1)/2))) ψ := by
  have a := rails_ahead (G := G) Q w.side T
  have f := rails_faces (G := G) Q w.side T
  have Fr := h.frame a f
  let B := E.image (moved ((T+1) • unit 0))
  have hB : ∀ i ∈ B, i.1 0 = T+1 := fun i hi => by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    change (j.1 + (T+1) • unit 0) 0 = _
    rw [Pi.add_apply,tick_self,(w.base j hj).1]
    push_cast
    ring
  have all (M : Matrix I J ℂ) := h.lead_all (c := Real.exp (-(σ*(2*T+1)/2))) hb le_rfl a f
    (Ψ := hook w.cont T M) (B := B) (fun x y k => congrArg (fun A => ofMat (Aᴴ * M))
      (w.uses _ _ fun e he => k _ (Finset.mem_image_of_mem _ he)))
    (w.halves h hb inj s0 loops T M) T (fun i hi t _ t2 => by have := hB i hi; omega)
    (fun t t1 t2 => rails_calm Q w.time t1 t2) F hF
  rw [hook_sum w.cont T cX ψ e]
  refine Slow.sum Fr _ fun i _ => Slow.sum Fr _ fun j _ => Slow.add Fr
    (all _ _ ⟨ContinuousMap.continuous _,fun x y k => ?_⟩)
    (all _ _ ⟨ContinuousMap.continuous _,fun x y k => ?_⟩)
  · exact congrArg (fun A : Matrix I J ℂ => (A i j).re) (uX x y fun e he => inj (k e he))
  exact congrArg (fun A : Matrix I J ℂ => (A i j).im) (uX x y fun e he => inj (k e he))

end

end
end Theory.WilsonScreening
