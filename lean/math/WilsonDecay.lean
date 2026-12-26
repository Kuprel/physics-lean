import math.WilsonSandwich
import math.WilsonWeakTension

/-!
# The energy of a string of length R

Let A be an observable with static charges at the ends of a line of length R, which is any
continuous function of the matrices of spatial links between the ends. One step in time costs at
least the factor exp(-σR), where σ is the string tension (`Limit.charged_decay`):

  corr 1 ≤ exp(-σR) corr 0.

For the straight line this is the decay of the Wilson loops. The point is that it holds for all
observables. For the proof the string runs along the time axis of the axial gauge and moves along
the axis 1. The charges then become two rails, transports by the links of the axis 1 in the slices
0 and R. The product of the coefficients of both rails is a product of Wilson loops
(`Limit.rail_mean`), and `Limit.ruled` passes to all functions of the slices between the rails.
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## Loops in the axial gauge -/

section
variable [Extra] {G : Type} [Group G]

theorem path_fold (a : Axis) (ha : a ≠ 0) (v : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    path a v n (fold x) = path a (Function.update v 0 (1 - v 0)) n x := by
  have t : (unit a : Axis → ℤ) 0 = 0 := by simp [unit,ha.symm]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih]
    refine congrArg (_ * x ·) (Prod.ext (funext fun b => ?_) rfl)
    by_cases k : b = 0
    · subst k
      simp [opp,t]
    simp [opp,k]

theorem path_time (v : Axis → ℤ) (n : ℕ) (x : Cell → G) : path 0 v n (axial x) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path,ih,axial_time,one_mul]

theorem loop_regauge (a j : Axis) (y : Axis → ℤ) (r T : ℕ) (h : (Axis → ℤ) → G) (x : Cell → G) :
    loop a j y r T (regauge h x) = h y * loop a j y r T x * (h y)⁻¹ := by
  simp only [loop,path_regauge]
  rw [add_right_comm y (r • unit j) (T • unit a)]
  group

theorem stack_path {N : Type} [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)
    (v : Axis → ℤ) (n : ℕ) (z : Cell → G) :
    stack (fun z => R.ρ (z (v,1))) 1 n z = R.ρ (path 1 v n z) := by
  induction n generalizing z with
  | zero => exact (map_one _).symm
  | succ n ih =>
    change R.ρ (z (v,1)) * stack _ 1 n (shift (ahead 1) z) = _
    rw [ih,← map_mul,path_shift,add_comm n 1,path_add,path_one]

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)

theorem trace_conj (h g : G) : R.trace (h * g * h⁻¹) = R.trace g := by
  rw [R.cyclic,← mul_assoc,inv_mul_cancel,one_mul]

theorem rho_inner [Nonempty N] (g h : G) :
    ⟪R.ρ h,R.ρ g⟫_ℝ = Fintype.card N * R.trace (g * h⁻¹) := by
  have c : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [R.cyclic,inner_def,← R.unitary,← map_mul,Colour.trace,mul_div_cancel₀ _ c]

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- A rail and its mirror image are two sides of a Wilson loop. -/
theorem _root_.Theory.WilsonVacuum.Limit.rail_mean (h : Limit R ν β P) {v : Axis → ℤ} {t : ℕ}
    (ht : v 0 = t+1) (n : ℕ) :
    ∫ z, ⟪ofMat (R.ρ (path 1 v n (fold z))),ofMat (R.ρ (path 1 v n z))⟫_ℝ ∂P.map axial =
      Fintype.card N * mean R P (2*t+1) n := by
  have cρ := R.cont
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
  have c1 : Continuous fun z : Cell → G => ofMat (R.ρ (path 1 v n (fold z))) :=
    ofMat_cont.comp (cρ.comp (cp.comp cv))
  have c2 : Continuous fun z : Cell → G => ofMat (R.ρ (path 1 v n z)) :=
    ofMat_cont.comp (cρ.comp cp)
  rw [axial_mean (c1.inner c2),← h.any_loop (R := R) (a := 1) (j := 0) (Ne.symm WilsonMidplane.apart)
    w (2*t+1) n,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have k : R.trace (loop 1 0 w (2*t+1) n x) =
      R.trace (path 1 w n (axial x) * (path 1 v n (axial x))⁻¹) := by
    rw [← trace_conj R (line x w),← loop_regauge]
    change R.trace (loop 1 0 w (2*t+1) n (axial x)) = _
    rw [loop,path_time,path_time,e,mul_one,inv_one,mul_one]
  rw [k,← rho_inner,path_fold 1 WilsonMidplane.apart,real_inner_comm]
  rfl

theorem _root_.Theory.WilsonVacuum.Limit.mean_exp (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {r : ℕ} (hr : 1 ≤ r) (T : ℕ) :
    mean R P r T ≤ Real.exp (-(tension R P * r))^T := by
  have := h.prob
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    simp [mean,loop,path,R.identity]
  have a := tension_rate h hb.le hr hT
  have p := h.mean_pos hb small r T
  have rt : 0 < (r : ℝ) * T := mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hT)
  rw [rate,le_div_iff₀ rt] at a
  rw [← Real.exp_natCast_mul,← Real.log_le_iff_le_exp p]
  linarith only [a]

/-- **One step of a string between two rails.** -/
theorem _root_.Theory.WilsonVacuum.Limit.decay (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {u v : Axis → ℤ} {T : ℕ} (u0 : u 0 = 0)
    (u1 : u 1 = 0) (v0 : v 0 = T+1) (v1 : v 1 = 0) {S : Finset Cell}
    (hS : ∀ i ∈ S, i.2 ≠ 0 ∧ i.2 ≠ 1 ∧ i.1 1 = 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1)
    {W : C(Cell → G,Frob N)} (tW : Thru R S W) :
    ∫ z, ⟪W z,sand (R.ρ (z (u,1))) (R.ρ (z (v,1))) (W (shift (ahead 1) z))⟫_ℝ ∂P.map axial ≤
      Real.exp (-(tension R P * (T+1 : ℕ))) * ∫ z, ‖W z‖^2 ∂P.map axial := by
  classical
  have := h.prob
  have ap : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  have cρ := R.cont
  have cl (e : Cell) : Continuous fun z : Cell → G => R.ρ (z e) := cρ.comp (continuous_apply e)
  let Λ : C(Cell → G,Frob N →L[ℝ] Frob N) :=
    ⟨fun z => sand (R.ρ (z (u,1))) (R.ρ (z (v,1))),sand_cont (cl _) (cl _)⟩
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
      R.ρ (reflectAlong 1 (shift (WilsonRail.ahead 1) z) (w,1)) = (R.ρ (z (w,1)))ᴴ := by
    rw [mirror_apply,ite_eq_left rfl,R.unitary]
    refine congrArg (fun e => (R.ρ (z e))ᴴ) (Prod.ext (funext fun b => ?_) rfl)
    by_cases k : b = 1
    · subst k; simp [facing,unit,w1]
    simp [facing,k,unit]
  have faces : Faces 1 Λ Λ := fun z X Y => by
    change ⟪sand (R.ρ (reflectAlong 1 _ (u,1))) (R.ρ (reflectAlong 1 _ (v,1))) X,Y⟫_ℝ =
      ⟪X,sand (R.ρ (z (u,1))) (R.ρ (z (v,1))) Y⟫_ℝ
    rw [turned u u1,turned v v1,sand_adjoint,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have calm : ∀ t : ℤ, 1 ≤ t → t ≤ T → Calm Λ t := fun t t1 t2 z i g hi _ => by
    have a : (u,(1:Axis)) ≠ i := fun k => by
      have : u 0 = i.1 0 := congrArg (fun e : Cell => e.1 0) k
      omega
    have b : (v,(1:Axis)) ≠ i := fun k => by
      have : v 0 = i.1 0 := congrArg (fun e : Cell => e.1 0) k
      omega
    change sand (R.ρ (Function.update z i g (u,1))) (R.ρ (Function.update z i g (v,1))) = _
    rw [Function.update_of_ne a,Function.update_of_ne b]
    rfl
  let σ := tension R P
  let c := Real.exp (-(σ * (T+1 : ℕ)))
  have late {w : Axis → ℤ} (hw : 1 ≤ w 0) : Late fun z : Cell → G => R.ρ (z (w,1)) :=
    ⟨{(w,1)},by simp [ap,hw],fun x y k => congrArg R.ρ (k (w,1) (by simp))⟩
  have n0 : 0 ≤ (Fintype.card N : ℝ) := Nat.cast_nonneg _
  have rail {w : Axis → ℤ} {t : ℕ} (hw : w 0 = t+1) (n : ℕ) :
      ∫ z, ⟪ofMat (stack (fun z => R.ρ (z (w,1))) 1 (2*n) (fold z)),
        ofMat (stack (fun z => R.ρ (z (w,1))) 1 (2*n) z)⟫_ℝ ∂P.map axial ≤
          Fintype.card N * Real.exp (-(σ * (2*t+1 : ℕ)))^(2*n) := by
    simp only [stack_path]
    rw [h.rail_mean hw]
    exact mul_le_mul_of_nonneg_left (h.mean_exp hb small (by omega) _) n0
  have split (i j : N) (x : ℂ) : Split P Λ 1 c (ofMat (Matrix.single i j x)) := by
    have k := h.split_sand (r := 1) (c := c) hb.le (U := fun z => R.ρ (z (u',1)))
      (V := fun z => R.ρ (z (v,1))) (cl _) (late u'0.ge) (cl _) (late (by omega)) n0 n0
      (Eventually.of_forall (rail (t := 0) (by simpa using u'0))) (Eventually.of_forall (rail v0))
      (by
        rw [← Real.exp_add,sq,← Real.exp_add]
        congr 1
        push_cast
        ring) i j x
    have e : (fun z : Cell → G => sand (R.ρ (fold z (u',1))) (R.ρ (z (v,1)))) = Λ := by
      funext z
      change sand (R.ρ (z (opp (u',1)))) _ = _
      rw [o]
      rfl
    rwa [e] at k
  have slow := h.slow_matrix ahead faces (c := c) (S := S) (fun i j x =>
    h.ruled hb le_rfl ahead faces (split i j x) T calm S fun i hi => by
      obtain ⟨a,_,_,b,d⟩ := hS i hi
      exact ⟨a,b,d⟩) tW
  have half : W ∈ Half (Frob N) := ⟨S,fun i hi => (hS i hi).2.2.1.ge,tW.sees⟩
  have F := h.frame ahead faces
  have b1 := slow.bound F half
  have b2 := schwarz (F.symm _ _) F.pos half (F.keep _ half)
  have p0 := F.pos _ half
  have c0 : 0 ≤ c := (Real.exp_pos _).le
  have fixed (z : Cell → G) : W (reflectAlong 1 z) = W z := tW.sees _ _ fun i hi => by
    obtain ⟨_,a,b,_,_⟩ := hS i hi
    rw [mirror_apply,ite_eq_right a]
    refine congrArg z (Prod.ext (funext fun t => ?_) rfl)
    by_cases k : t = 1
    · subst k; simp [facing,a,b]
    simp [facing,k]
  have e1 : pr P (Frob N) W W = ∫ z, ‖W z‖^2 ∂P.map axial := by
    rw [pr_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [fixed,real_inner_self_eq_norm_sq]
  have e2 : pr P (Frob N) W (trans Λ 1 W) = ∫ z, ⟪W z,
      sand (R.ρ (z (u,1))) (R.ρ (z (v,1))) (W (shift (WilsonRail.ahead 1) z))⟫_ℝ ∂P.map axial := by
    rw [pr_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [fixed]
    rfl
  rw [← e1,← e2]
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg c0 p0))
  calc _ ≤ _ := b2
    _ ≤ pr P (Frob N) W W * (c^2 * pr P (Frob N) W W) := mul_le_mul_of_nonneg_left b1 p0
    _ = _ := by ring

end

end
end Theory.WilsonRail
