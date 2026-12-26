import math.WilsonTwoColours

/-!
# The energy of a string between charges of any representation

The action uses the representation ρ of R, and the static charges use any unitary representation S.
Suppose that the Wilson loops of S with the side 2T+1 decay at least like c² to the power of the
other side. Then n steps in time cost at least the factor cⁿ for every observable with the
charges of S at the distance T+1 (`Limit.string_power`, `Limit.charge_decay`). This is the theorem
of `math.WilsonCharges` without its hypothesis on the size of β and with a second representation.
The proof is the same: the charges become two rails, and the growth of all functions of the slices
between the rails is the growth of the constant functions.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] [Nonempty I] {R : Colour G N}
  {S : Colour G I} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)}

variable (S) in
/-- A rail and its mirror image are two sides of a Wilson loop. -/
theorem _root_.Theory.WilsonVacuum.Limit.rails (h : Limit R ν β P) {v : Axis → ℤ} {t : ℕ}
    (ht : v 0 = t+1) (n : ℕ) :
    ∫ z, ⟪ofMat (S.ρ (path 1 v n (fold z))),ofMat (S.ρ (path 1 v n z))⟫_ℝ ∂P.map axial =
      Fintype.card I * mean S P (2*t+1) n := by
  have cρ := S.cont
  have cv := fold_cont (G := G)
  have cp := path_cont (G := G) 1 v n
  let w : Axis → ℤ := Function.update v 0 (1 - v 0)
  have e : w + (2*t+1) • unit 0 = v := by
    funext b
    by_cases k : b = 0
    · subst k
      simp only [w,Pi.add_apply,Function.update_self,tick_self,ht]
      push_cast
      ring
    simp only [w,Pi.add_apply,Function.update_of_ne k,tick_ne _ k,add_zero]
  have c1 : Continuous fun z : Cell → G => ofMat (S.ρ (path 1 v n (fold z))) :=
    ofMat_cont.comp (cρ.comp (cp.comp cv))
  have c2 : Continuous fun z : Cell → G => ofMat (S.ρ (path 1 v n z)) :=
    ofMat_cont.comp (cρ.comp cp)
  rw [axial_mean (c1.inner c2),← h.loops_any S (a := 1) (j := 0) (Ne.symm WilsonMidplane.apart)
    w (2*t+1) n,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have k : S.trace (loop 1 0 w (2*t+1) n x) =
      S.trace (path 1 w n (axial x) * (path 1 v n (axial x))⁻¹) := by
    rw [← trace_conj S (line x w),← loop_regauge]
    change S.trace (loop 1 0 w (2*t+1) n (axial x)) = _
    rw [loop,path_time,path_time,e,mul_one,inv_one,mul_one]
  rw [k,← rho_inner,path_fold 1 WilsonMidplane.apart,real_inner_comm]
  rfl

omit [Fintype N] [DecidableEq N] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group G] in
/-- The exchange of the axes 0 and 1 maps steps along the axis 1 to steps along the axis 0. -/
theorem turn_steps (n : ℕ) (z : Cell → G) :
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

variable [Nonempty N]

/-- **A string between two rails after n steps.** -/
theorem _root_.Theory.WilsonVacuum.Limit.string_step (h : Limit R ν β P) (hb : 0 < β)
    {u v : Axis → ℤ} {T : ℕ} (u0 : u 0 = 0) (u1 : u 1 = 0) (v0 : v 0 = T+1) (v1 : v 1 = 0)
    {B : Finset Cell} (hB : ∀ i ∈ B, i.2 ≠ 0 ∧ i.2 ≠ 1 ∧ i.1 1 = 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1)
    {W : C(Cell → G,Frob I)} (tW : Thru R B W) {c K : ℝ} (c0 : 0 ≤ c) (K0 : 0 ≤ K)
    (loops : ∀ᶠ n in atTop, mean S P (2*T+1) (2*n) ≤ K * (c^2)^(2*n)) (n : ℕ) :
    ∫ z, ⟪W z,sand (S.ρ (path 1 u n z)) (S.ρ (path 1 v n z)) (W (shift (ahead n) z))⟫_ℝ
      ∂P.map axial ≤ c^n * ∫ z, ‖W z‖^2 ∂P.map axial := by
  classical
  have := h.prob
  have ap : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  have cρ := S.cont
  have cl (e : Cell) : Continuous fun z : Cell → G => S.ρ (z e) := cρ.comp (continuous_apply e)
  let Λ : C(Cell → G,Frob I →L[ℝ] Frob I) :=
    ⟨fun z => sand (S.ρ (z (u,1))) (S.ρ (z (v,1))),sand_cont (cl _) (cl _)⟩
  let u' : Axis → ℤ := u + unit 0
  have u'0 : u' 0 = 1 := by simp [u',u0,unit]
  have o : opp (u',1) = (u,1) := by
    refine Prod.ext (funext fun b => ?_) rfl
    by_cases k : b = 0
    · subst k; simp [opp,u'0,u0]
    simp [opp,k,u',unit]
  have ahead : Ahead Λ := ⟨{(u,1),(v,1)},by simp [u1,v1],fun x y k => by
    change sand _ _ = sand _ _
    rw [k (u,1) (by simp),k (v,1) (by simp)]⟩
  have turned (w : Axis → ℤ) (w1 : w 1 = 0) (z : Cell → G) :
      S.ρ (reflectAlong 1 (shift (WilsonRail.ahead 1) z) (w,1)) = (S.ρ (z (w,1)))ᴴ := by
    rw [mirror_apply,ite_eq_left rfl,S.unitary]
    refine congrArg (fun e => (S.ρ (z e))ᴴ) (Prod.ext (funext fun b => ?_) rfl)
    by_cases k : b = 1
    · subst k; simp [facing,unit,w1]
    simp [facing,k,unit]
  have faces : Faces 1 Λ Λ := fun z X Y => by
    change ⟪sand (S.ρ (reflectAlong 1 _ (u,1))) (S.ρ (reflectAlong 1 _ (v,1))) X,Y⟫_ℝ =
      ⟪X,sand (S.ρ (z (u,1))) (S.ρ (z (v,1))) Y⟫_ℝ
    rw [turned u u1,turned v v1,sand_adjoint,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have calm : ∀ t : ℤ, 1 ≤ t → t ≤ T → Calm Λ t := fun t t1 t2 z i g hi _ => by
    have a : (u,(1:Axis)) ≠ i := fun k => by
      have : u 0 = i.1 0 := congrArg (fun e : Cell => e.1 0) k
      omega
    have b : (v,(1:Axis)) ≠ i := fun k => by
      have : v 0 = i.1 0 := congrArg (fun e : Cell => e.1 0) k
      omega
    change sand (S.ρ (Function.update z i g (u,1))) (S.ρ (Function.update z i g (v,1))) = _
    rw [Function.update_of_ne a,Function.update_of_ne b]
    rfl
  have late {w : Axis → ℤ} (hw : 1 ≤ w 0) : Late fun z : Cell → G => S.ρ (z (w,1)) :=
    ⟨{(w,1)},by simp [ap,hw],fun x y k => congrArg S.ρ (k (w,1) (by simp))⟩
  have n0 : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
  have rail {w : Axis → ℤ} {t : ℕ} (hw : w 0 = t+1) (n : ℕ) :
      ∫ z, ⟪ofMat (stack (fun z => S.ρ (z (w,1))) 1 (2*n) (fold z)),
        ofMat (stack (fun z => S.ρ (z (w,1))) 1 (2*n) z)⟫_ℝ ∂P.map axial =
          Fintype.card I * mean S P (2*t+1) (2*n) := by
    simp only [stack_path]
    exact h.rails S hw _
  have short : ∀ᶠ n in atTop, ∫ z, ⟪ofMat (stack (fun z => S.ρ (z (u',1))) 1 (2*n) (fold z)),
      ofMat (stack (fun z => S.ρ (z (u',1))) 1 (2*n) z)⟫_ℝ ∂P.map axial ≤
        Fintype.card I * (1:ℝ)^(2*n) := Eventually.of_forall fun n => by
    rw [rail (t := 0) (by simpa using u'0),one_pow]
    exact mul_le_mul_of_nonneg_left (h.loops_le S _ _) n0
  have long : ∀ᶠ n in atTop, ∫ z, ⟪ofMat (stack (fun z => S.ρ (z (v,1))) 1 (2*n) (fold z)),
      ofMat (stack (fun z => S.ρ (z (v,1))) 1 (2*n) z)⟫_ℝ ∂P.map axial ≤
        Fintype.card I * K * (c^2)^(2*n) := by
    filter_upwards [loops] with n hn
    rw [rail v0,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn n0
  have split (i j : I) (x : ℂ) : Split P Λ 1 c (ofMat (Matrix.single i j x)) := by
    have k := h.split_sand (r := 1) (c := c) hb.le (U := fun z => S.ρ (z (u',1)))
      (V := fun z => S.ρ (z (v,1))) (cl _) (late u'0.ge) (cl _) (late (by omega)) n0
      (mul_nonneg n0 K0) short long (one_mul _) i j x
    have e : (fun z : Cell → G => sand (S.ρ (fold z (u',1))) (S.ρ (z (v,1)))) = Λ := by
      funext z
      change sand (S.ρ (z (opp (u',1)))) _ = _
      rw [o]
      rfl
    rwa [e] at k
  have slow := h.slow_matrix ahead faces (c := c) (S := B) (fun i j x =>
    h.ruled hb le_rfl ahead faces (split i j x) T calm B fun i hi => by
      obtain ⟨a,_,_,b,d⟩ := hB i hi
      exact ⟨a,b,d⟩) tW
  have half : W ∈ WilsonRail.Half (Frob I) := ⟨B,fun i hi => (hB i hi).2.2.1.ge,tW.sees⟩
  have F := h.frame ahead faces
  have b1 := slow.uniform F (I := 0) (by simpa using half) n
  rw [Nat.add_zero,pow_zero,one_apply_eq_self] at b1
  have b2 := schwarz (F.symm _ _) F.pos half (F.iterate_keep half n)
  have p0 := F.pos _ half
  have fixed (z : Cell → G) : W (reflectAlong 1 z) = W z := tW.sees _ _ fun i hi => by
    obtain ⟨_,a,b,_,_⟩ := hB i hi
    rw [mirror_apply,ite_eq_right a]
    refine congrArg z (Prod.ext (funext fun t => ?_) rfl)
    by_cases k : t = 1
    · subst k; simp [facing,a,b]
    simp [facing,k]
  have e1 : pr P (Frob I) W W = ∫ z, ‖W z‖^2 ∂P.map axial := by
    rw [pr_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [fixed,real_inner_self_eq_norm_sq]
  have e2 : pr P (Frob I) W (((trans Λ 1)^n) W) = ∫ z, ⟪W z,sand (S.ρ (path 1 u n z))
      (S.ρ (path 1 v n z)) (W (shift (WilsonRail.ahead n) z))⟫_ℝ ∂P.map axial := by
    rw [pr_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have k := climb_sand (fun z : Cell → G => S.ρ (z (u,1))) (fun z => S.ρ (z (v,1))) 1 n z
    rw [stack_path,stack_path] at k
    rw [fixed,trans_pow,mul_one]
    exact congrArg (fun L : Frob I →L[ℝ] Frob I =>
      ⟪W z,L (W (shift (WilsonRail.ahead n) z))⟫_ℝ) k
  rw [← e1,← e2]
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg c0 n) p0))
  calc _ ≤ _ := b2
    _ ≤ pr P (Frob I) W W * (c^(2*n) * pr P (Frob I) W W) := mul_le_mul_of_nonneg_left b1 p0
    _ = _ := by ring

/-- **Time costs at least the energy of a string between the charges.** The charges belong to any
representation S, and β is any positive number. -/
theorem _root_.Theory.WilsonVacuum.Limit.string_power (h : Limit R ν β P) (hb : 0 < β)
    {E : Finset Cell} {p q : Axis → ℤ} {A : (Cell → G) → Matrix I I ℂ} (k : Charged S E p q A)
    (t : ∀ x y : Cell → G, (∀ e ∈ E, R.ρ (x e) = R.ρ (y e)) → A x = A y) {T : ℕ}
    (hE : ∀ e ∈ E, 0 ≤ e.1 1 ∧ e.1 1 ≤ T+1) (p1 : p 1 = 0) (q1 : q 1 = T+1) {c K : ℝ}
    (c0 : 0 ≤ c) (K0 : 0 ≤ K)
    (loops : ∀ᶠ n in atTop, mean S P (2*T+1) (2*n) ≤ K * (c^2)^(2*n)) (n : ℕ) :
    corr P A n ≤ c^n * corr P A 0 := by
  classical
  have := h.prob
  have ap : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  have cA := k.cont
  have ct := turn_cont (A := ℤ) (G := G) (swap 1)
  have cc := carry_cont (G := G) n
  let W : C(Cell → G,Frob I) :=
    ⟨fun z => ofMat (A (turn (swap 1) (quiet z))),ofMat_cont.comp (cA.comp (ct.comp quiet_cont))⟩
  let B : Finset Cell := (E.filter fun e => e.2 ≠ 1).image fun e => (e.1 ∘ swap 1,e.2)
  have hB : ∀ i ∈ B, i.2 ≠ 0 ∧ i.2 ≠ 1 ∧ i.1 1 = 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1 := fun i hi => by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨m,n⟩ := Finset.mem_filter.mp he
    have a := k.base e m
    have b := hE e m
    exact ⟨a.2,n,by simpa using a.1,by simpa using b.1,by simpa using b.2⟩
  have tW : Thru R B W := ⟨W.continuous,fun x y l => t _ _ fun e he => by
    change R.ρ (quiet x (e.1 ∘ swap 1,(swap 1).symm e.2)) =
      R.ρ (quiet y (e.1 ∘ swap 1,(swap 1).symm e.2))
    by_cases n : e.2 = 1
    · have z : (swap 1 : Equiv.Perm Axis).symm e.2 = 0 := by rw [n,swap_side]
      rw [quiet_time _ (e := (e.1 ∘ swap 1,_)) z,quiet_time _ (e := (e.1 ∘ swap 1,_)) z]
    have a := (k.base e he).2
    rw [swap_other a n,quiet_space _ (e := (e.1 ∘ swap 1,e.2)) a,
      quiet_space _ (e := (e.1 ∘ swap 1,e.2)) a]
    exact l _ (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,n⟩,rfl⟩)⟩
  have key := h.string_step hb (u := p ∘ swap 1) (v := q ∘ swap 1) (T := T)
    (by simpa using p1) (by simpa using k.start) (by simpa using q1) (by simpa using k.stop) hB tW
    c0 K0 loops n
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
  have e1 : corr P A n = ∫ z, ⟪W z,sand (S.ρ (path 1 (p ∘ swap 1) n z))
      (S.ρ (path 1 (q ∘ swap 1) n z)) (W (shift (ahead n) z))⟫_ℝ ∂P.map axial := by
    have f1 : Continuous fun x => ⟪ofMat (A (carry n x)),ofMat (A x)⟫_ℝ :=
      (cA'.comp cc).inner cA'
    refine (h.turned_mean f1 fun g x => ?_).trans ?_
    · rw [carry_regauge]
      exact pair g _ _
    refine integral_congr_ae ?_
    filter_upwards [axial_quiet P] with z hz
    change _ = ⟪ofMat (A (turn (swap 1) (quiet z))),ofMat (S.ρ (path 1 (p ∘ swap 1) n z) *
      A (turn (swap 1) (quiet (shift (ahead n) z))) * (S.ρ (path 1 (q ∘ swap 1) n z))ᴴ)⟫_ℝ
    rw [quiet_shift,hz,real_inner_comm,turn_steps,carry,k.gauge,path_turn,path_turn,S.unitary,
      swap_time]
  rw [e0,e1]
  exact key

/-- One step in time. -/
theorem _root_.Theory.WilsonVacuum.Limit.charge_decay (h : Limit R ν β P) (hb : 0 < β)
    {E : Finset Cell} {p q : Axis → ℤ} {A : (Cell → G) → Matrix I I ℂ} (k : Charged S E p q A)
    (t : ∀ x y : Cell → G, (∀ e ∈ E, R.ρ (x e) = R.ρ (y e)) → A x = A y) {T : ℕ}
    (hE : ∀ e ∈ E, 0 ≤ e.1 1 ∧ e.1 1 ≤ T+1) (p1 : p 1 = 0) (q1 : q 1 = T+1) {c K : ℝ}
    (c0 : 0 ≤ c) (K0 : 0 ≤ K)
    (loops : ∀ᶠ n in atTop, mean S P (2*T+1) (2*n) ≤ K * (c^2)^(2*n)) :
    corr P A 1 ≤ c * corr P A 0 := by
  have a := h.string_power hb k t hE p1 q1 c0 K0 loops 1
  rwa [pow_one] at a

end

end
end Theory.WilsonScreening
