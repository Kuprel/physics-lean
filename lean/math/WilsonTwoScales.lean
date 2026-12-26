import math.WilsonPlanar
import math.WilsonDeepRoutes
import math.WilsonScaleSum

/-!
# The comparison of two scales with two transverse directions

For d ≥ 4 the paths have a second transverse direction. A staircase in the plane is compared with the
mean of all routes with a random height and a random depth, where the depth is at most the square
root of the scale. Few of these routes have common links, so the costs of all scales have a finite
sum.

* The mean over the routes at depth V of the plane has the same law as the mean at depth 0 at a later
  time, after an exchange of the directions 0 and 3 (`stair_deep`, `deep_step`).
* So the mean of the staircases in the plane is close to the mean of all routes (`flat_wide`), and
  some route of constant height is close to it (`some_hat`).

`Limit.spread` collects this in the form used in `math.WilsonScaleSum`.
-/

set_option autoImplicit false

namespace Theory.WilsonTwoScales
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonWords Theory.WilsonPathStep Theory.WilsonStairs Theory.WilsonDepth
open Theory.WilsonTension Theory.WilsonRoutes Theory.WilsonFar Theory.WilsonPlanar
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

variable [Deep]

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-! ## The two directions -/

theorem slab_depth (h : Limit R ν β P) (a n z : ℕ) :
    far R P (slab a n 0 z) (slab a n 0 0) = √(2*Fintype.card N) * √(lack R P n z) :=
  far_loop h (a := 3) (j := 1) axis31.symm (site a 0 0) n z fun x =>
    ⟨1,by rw [slab_base,slab_flat]; group⟩

/-- A staircase in the plane at depth V is close to the route with the random depth. -/
theorem deep_near (h : Limit R ν β P) (hb : 0 ≤ β) {K r : ℕ} (hr : 4 * 2^(2*K) ≤ r) (S U : ℕ)
    {V : ℕ} (hV : V < 2^K) :
    far R P (track (height (2*K) r S U) (fun _ => V) r)
      (track (height (2*K) r S U) (depth K r V U) r) ≤ √(2*Fintype.card N) *
        (2 * √(lack R P (2^(2*K)) (2^(2*K))) + 6 * ∑ j ∈ Finset.Ico 1 (2*K), side R P j) := by
  have hp := h.prob
  have c0 := Real.sqrt_nonneg (2*Fintype.card N : ℝ)
  set J := 2*K with hJ
  have rJ : rank J J = J := by unfold rank; omega
  let s (i : ℕ) : ℕ := S % 2^(rank J i)
  have ht (i : ℕ) (hi : i ≤ 2*J) (l : ℕ) : l % 2^((rank J i + 1)/2) ≤ 2^(rank J i) := by
    refine (Nat.mod_lt _ (by positivity)).le.trans (Nat.pow_le_pow_right two_pos ?_)
    omega
  have a := ends_far h hr U (y := height J r S U) (z := fun _ => V)
    (y' := core J r U (S % 2^J)) (z' := fun _ => V) (s := s) (t := fun _ => V)
    (s' := fun i => if i = J then S % 2^J else 0) (t' := fun _ => V) (n := 1)
    (fun i hi c l l' => ⟨height_level hr S U hi l l',rfl⟩)
    (fun i hi c l l' => ⟨core_level hr U _ hi l l',rfl⟩)
    ⟨by dsimp only [s]; rw [rJ,ite_eq_left rfl],rfl⟩ fun i hi ne => by
      dsimp only [s]
      rw [ite_eq_right ne,slab_height h]
      split_ifs with z
      · rw [z,pow_zero,Nat.mod_one,lack_zero h,Real.sqrt_zero,mul_zero]
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (side_le h hb hr U hi ne
        (Nat.mod_lt _ (by positivity)).le) c0
  have b := block_far h hr U (y := core J r U (S % 2^J)) (z := fun _ => V)
    (y' := core J r U (S % 2^J)) (z' := core J r U V) (s := S % 2^J) (t := V) (p := 0) (q := V)
    (p' := 0) (q' := 0) (D := √(2*Fintype.card N) * √(lack R P (2^J) (2^J)))
    (fun c _ => ⟨rfl,by simp⟩) (fun c _ => ⟨rfl,rfl⟩) fun a n hn => by
      rw [slab_depth h]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lack_mono h hb hn ?_)) c0
      exact hV.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have c := ends_far h hr U (y := core J r U (S % 2^J)) (z := core J r U V)
    (y' := height J r S U) (z' := depth K r V U)
    (s := fun i => if i = J then S % 2^J else 0) (t := fun i => if i = J then V else 0)
    (s' := s) (t' := fun i => V % 2^((rank J i + 1)/2)) (n := 2)
    (fun i hi c l l' => ⟨core_level hr U _ hi l l',core_level hr U V hi l l'⟩)
    (fun i hi c l l' => ⟨height_level hr S U hi l l',depth_level hr V U hi l l'⟩)
    ⟨by dsimp only [s]; rw [rJ,ite_eq_left rfl],by
      rw [rJ,ite_eq_left rfl,show (J+1)/2 = K by omega,Nat.mod_eq_of_lt hV]⟩ fun i hi ne => by
      dsimp only [s]
      rw [ite_eq_right ne,ite_eq_right ne,far_symm]
      refine (far_tri (slab_cont _ _ _ _) (slab_cont (mark J r U i)
        (mark J r U (i+1) - mark J r U i) 0 (V % 2^((rank J i + 1)/2)))
        (slab_cont _ _ _ _)).trans ?_
      rw [slab_height h,slab_depth h]
      split_ifs with z
      · rw [z,pow_zero,Nat.mod_one,Nat.mod_one,lack_zero h,
          Real.sqrt_zero]
        simp
      have u := mul_le_mul_of_nonneg_left (side_le h hb hr U hi ne
        (Nat.mod_lt S (show 0 < 2^(rank J i) by positivity)).le) c0
      have v := mul_le_mul_of_nonneg_left (side_le h hb hr U hi ne (ht i hi V)) c0
      linarith only [u,v]
  have t1 := far_tri (R := R) (P := P) (track_cont (height J r S U) (fun _ => V) r)
    (track_cont (core J r U (S % 2^J)) (fun _ => V) r) (track_cont (height J r S U) (depth K r V U) r)
  have t2 := far_tri (R := R) (P := P) (track_cont (core J r U (S % 2^J)) (fun _ => V) r)
    (track_cont (core J r U (S % 2^J)) (core J r U V) r)
    (track_cont (height J r S U) (depth K r V U) r)
  linarith only [a,b,c,t1,t2]

variable (K r : ℕ)

/-- The routes with a random height and a random depth. -/
def wide (γ : Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : List Step :=
  walk (height (2*K) r γ.1 γ.2.1) (depth K r γ.2.2 γ.2.1) r

instance : Nonempty (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) :=
  ⟨(⟨0,by positivity⟩,⟨0,by positivity⟩,⟨0,by positivity⟩)⟩

variable {K r}

theorem wide_route (γ : Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) :
    Route (site 0 0 0) (wide K r γ) (site r 0 0) := by
  have q := walk_route (height (2*K) r γ.1 γ.2.1) (depth K r γ.2.2 γ.2.1) r
  rwa [height_zero,height_end,depth_zero,depth_end] at q

theorem flat_four (h : Limit R ν β P) (hb : 0 < β) (hr : 4 * 2^(2*K) ≤ r)
    (s : 4 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) :
    drift P (average R (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K))) : ℝ)⁻¹)
      (flat (2*K) r)) 1 ≤
      2 * Fintype.card N * (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (r/4^K + 8*K)) := by
  refine (flat_step h hb hr s).trans_eq ?_
  have f : (4:ℝ)^K = 2^(2*K) := by rw [pow_mul]; norm_num
  rw [f]
  push_cast
  ring

theorem wide_step (h : Limit R ν β P) (hb : 0 < β) (hr : 16 * 2^(2*K) ≤ r)
    (s : 4 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) :
    drift P (average R (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹)
      (wide K r)) 1 ≤
      2 * Fintype.card N * (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (84 + r/8^K)) := by
  refine family_step h hb (site_time 0 0 0) (site_time r 0 0) wide_route
    (fun γ => walk_nodup _ _ r) (fun γ e he => walk_base he)
    (M := 2*r) (fun γ δ => ?_) (fun γ => ?_) (by linarith only [s])
  · exact_mod_cast (common_walk _ _ _ _ r).trans (both_le hr γ.1 γ.2.1 γ.2.2 _ _)
  have a : ∑ δ, (common (wide K r γ) (wide K r δ)).card ≤
      2^(2*K) * (r + 84 * (2^(2*K) * 2^K)) := by
    refine le_trans (Finset.sum_le_sum fun δ _ => common_walk _ _ _ _ r) ?_
    refine le_trans (le_of_eq ?_) (common_sum (K := K) (by omega) γ.1 γ.2.1 γ.2.2)
    let g (S U V : ℕ) : ℕ := both r (height (2*K) r γ.1 γ.2.1) (depth K r γ.2.2 γ.2.1)
      (height (2*K) r S U) (depth K r V U)
    change ∑ δ : Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K), g δ.1 δ.2.1 δ.2.2 =
      ∑ S ∈ Finset.range (2^(2*K)), ∑ U ∈ Finset.range (2^(2*K)), ∑ V ∈ Finset.range (2^K), g S U V
    rw [Fintype.sum_prod_type,Finset.sum_range]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Fintype.sum_prod_type,Finset.sum_range]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_range]
  have b : (∑ δ, ((common (wide K r γ) (wide K r δ)).card : ℝ)) ≤
      2^(2*K) * (r + 84 * (2^(2*K) * 2^K)) := by exact_mod_cast a
  refine b.trans_eq ?_
  have c : (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ) =
      2^(2*K) * (2^(2*K) * 2^K) := by simp
  have f : (8:ℝ)^K = 2^(2*K) * 2^K := by rw [pow_mul,← mul_pow]; norm_num
  rw [c,f]
  field_simp
  ring

/-! ## Moving the staircases to another depth -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- After the exchange of the directions 0 and 3, a later time is a larger depth. -/
theorem stair_deep {y : ℕ → ℕ} {n : ℕ} (h0 : y 0 = 0) (hn : y n = 0) (V : ℕ) (x : Cell → G) :
    hol (WilsonStaircase.stair y n) (carry V (turn (Equiv.swap 0 3) x)) =
      track y (fun _ => V) n x := by
  have s0 : (Equiv.swap (0 : Axis) 3).symm 0 = 3 := by rw [Equiv.symm_swap,Equiv.swap_apply_left]
  have s1 : (Equiv.swap (0 : Axis) 3).symm 1 = 1 := by
    rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne axis10 axis31.symm]
  have s2 : (Equiv.swap (0 : Axis) 3).symm 2 = 2 := by
    rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne axis20 axis32.symm]
  have p (c d : ℕ) : WilsonStaircase.spot c d ∘ Equiv.swap (0 : Axis) 3 = site c d 0 := by
    funext a
    rw [site_spot,Function.comp_apply]
    by_cases h : a = 0
    · rw [h,Equiv.swap_apply_left]
      simp [WilsonStaircase.spot,axis31,axis32,axis10.symm,axis20.symm]
    by_cases k : a = 3
    · rw [k,Equiv.swap_apply_right]
      simp [WilsonStaircase.spot,axis31,axis32,axis10.symm,axis20.symm]
    rw [Equiv.swap_apply_of_ne_of_ne h k]
  have q (c d : ℕ) : (WilsonStaircase.spot c d + V • unit 0) ∘ Equiv.swap (0 : Axis) 3 =
      WilsonStaircase.spot c d + V • unit 3 := by
    funext a
    have e := congrFun (p c d) a
    rw [site_spot,Function.comp_apply] at e
    rw [Function.comp_apply,Pi.add_apply,Pi.add_apply,e,WilsonStaircase.unit_steps,
      WilsonStaircase.unit_steps]
    by_cases h : a = 0
    · rw [h,Equiv.swap_apply_left,ite_eq_right axis30,ite_eq_right axis30.symm]
    by_cases k : a = 3
    · rw [k,Equiv.swap_apply_right,ite_eq_left rfl,ite_eq_left rfl]
    rw [Equiv.swap_apply_of_ne_of_ne h k,ite_eq_right h,ite_eq_right k]
  have t := WilsonStaircase.hol_stair y n (shift (V • unit 3) x)
  rw [h0,hn,WilsonStaircase.rise_zero,WilsonStaircase.rise_zero,inv_one,one_mul,mul_one] at t
  rw [carry,(WilsonStaircase.stair_route y n).gauge,h0,hn,path_turn,path_turn,s0,p,p,track_deep,← t]
  congr 2
  refine hol_congr fun a ha => ?_
  rcases WilsonStaircase.mem_stair (List.mem_map_of_mem ha) with ⟨c,_,e⟩ | ⟨c,_,i,_,e⟩
  · rw [e]
    simp only [shift,turn,WilsonStaircase.across,q,s1]
  rw [e]
  simp only [shift,turn,WilsonStaircase.upward,q,s2]

/-- The mean of the staircases in the plane at depth V. -/
def deep (R : Colour G N) (K r V : ℕ) (x : Cell → G) : Matrix N N ℂ :=
  ∑ γ : Fin (2^(2*K)) × Fin (2^(2*K)), (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K))) : ℝ)⁻¹ •
    R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => V) r x)

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty N] in
theorem deep_cont (V : ℕ) : Continuous (deep (G := G) R K r V) :=
  continuous_finsetSum _ fun γ _ => by
    have c := R.cont.comp (track_cont (G := G) (height (2*K) r γ.1 γ.2) (fun _ => V) r)
    exact c.const_smul (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K))) : ℝ)⁻¹

omit [Nonempty N] in
theorem deep_drift (h : Limit R ν β P) (V : ℕ) :
    root P (fun x => deep R K r V x - deep R K r 0 x) =
      √(drift P (average R (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K))) : ℝ)⁻¹)
        (flat (2*K) r)) V) := by
  set A := average R (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K))) : ℝ)⁻¹) (flat (2*K) r)
  have cA : Continuous A := average_cont R _ _
  have cc := carry_cont (G := G) V
  have e (V : ℕ) (x : Cell → G) : A (carry V (turn (Equiv.swap 0 3) x)) = deep R K r V x := by
    simp only [A,WilsonPathStep.average,deep,flat]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [stair_deep (height_zero _ _) (height_end _ _)]
  have e0 (x : Cell → G) : A (turn (Equiv.swap 0 3) x) = deep R K r 0 x := by
    rw [← e,carry_zero]
  rw [root,drift,← mean_real (h.turn (Equiv.swap 0 3)) (f := fun x => ‖A (carry V x) - A x‖^2)
    (((cA.comp cc).sub cA).norm.pow 2)]
  simp only [e,e0]

theorem deep_step (h : Limit R ν β P) (hb : 0 < β) (hr : 4 * 2^(2*K) ≤ r)
    (s : 4 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) {V : ℕ} (hV : V ≤ 2^K) :
    root P (fun x => deep R K r V x - deep R K r 0 x) ≤ √(2^K * (2 * Fintype.card N *
      (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (r/4^K + 8*K)))) := by
  have k := average_charged R (E := links (flat (2*K) r)) (fun e he => by
      obtain ⟨γ,_,q⟩ := Finset.mem_biUnion.mp he
      exact WilsonStaircase.stair_base (by rwa [names,List.mem_toFinset] at q))
    (WilsonStaircase.spot_time 0 0) (WilsonStaircase.spot_time r 0)
    (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K))) : ℝ)⁻¹) flat_route
    fun γ a ha => mem_links γ ha
  have st := flat_four (K := K) h hb hr s
  rw [deep_drift h]
  refine Real.sqrt_le_sqrt ?_
  rw [drift_eq k h] at st ⊢
  have l := (k.form h hb.le).linear V
  have a : (0:ℝ) ≤ V := Nat.cast_nonneg V
  have b := mul_le_mul_of_nonneg_left st a
  have c := mul_le_mul_of_nonneg_right (show (V:ℝ) ≤ 2^K by exact_mod_cast hV)
    (show 0 ≤ 2 * (Fintype.card N : ℝ) * (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) *
      (r/4^K + 8*K)) by positivity)
  linarith only [l,b,c]

/-! ## The comparison of two scales -/

/-- The mean of the staircases is close to the mean of the routes with random depth. -/
theorem flat_wide (h : Limit R ν β P) (hb : 0 < β) (hr : 4 * 2^(2*K) ≤ r)
    (s : 4 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) :
    root P (fun x => deep R K r 0 x - average R
      (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹) (wide K r) x) ≤
      √(2^K * (2 * Fintype.card N *
        (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (r/4^K + 8*K)))) +
      √(2*Fintype.card N) * (2 * √(lack R P (2^(2*K)) (2^(2*K))) +
        6 * ∑ j ∈ Finset.Ico 1 (2*K), side R P j) := by
  have hp := h.prob
  have cρ := R.cont
  set D := √(2^K * (2 * Fintype.card N *
        (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (r/4^K + 8*K)))) +
      √(2*Fintype.card N) * (2 * √(lack R P (2^(2*K)) (2^(2*K))) +
        6 * ∑ j ∈ Finset.Ico 1 (2*K), side R P j) with hD
  let Γ := Fin (2^(2*K)) × Fin (2^(2*K))
  let q : ℝ := (Fintype.card (Fin (2^K)) : ℝ)⁻¹
  let p : ℝ := (Fintype.card Γ : ℝ)⁻¹
  have q0 : (Fintype.card (Fin (2^K)) : ℝ) * q = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have p0 : (Fintype.card Γ : ℝ) * p = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let C (V : Fin (2^K)) (x : Cell → G) : Matrix N N ℂ :=
    ∑ γ : Γ, p • R.ρ (track (height (2*K) r γ.1 γ.2) (depth K r V γ.2) r x)
  have cC (V : Fin (2^K)) : Continuous (C V) :=
    continuous_finsetSum _ fun γ _ => by
      have c := cρ.comp (track_cont (G := G) (height (2*K) r γ.1 γ.2) (depth K r V γ.2) r)
      exact c.const_smul p
  have e (x : Cell → G) : deep R K r 0 x - average R
      (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹) (wide K r) x =
        ∑ V, q • (deep R K r 0 x - C V x) := by
    simp only [smul_sub,Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,q0,one_smul]
    have w (S U : Fin (2^(2*K))) (V : Fin (2^K)) : hol (wide K r (S,U,V)) x =
        track (height (2*K) r S U) (depth K r V U) r x := by
      rw [wide,hol_walk,height_zero,height_end,depth_zero,depth_end,rope_zero,rope_zero]
      simp
    have m : ((Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ))⁻¹ = q * p := by
      simp only [q,p,Γ,Fintype.card_prod,Nat.cast_mul]
      field_simp
    simp only [WilsonPathStep.average,C,Finset.smul_sum,smul_smul,m]
    rw [Finset.sum_comm,Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => by rw [w]
  simp only [e]
  refine root_avg (by positivity) q0 (fun V => (deep_cont 0).sub (cC V)) fun V => ?_
  refine (root_tri (deep_cont 0) (deep_cont (R := R) (K := K) (r := r) V) (cC V)).trans (add_le_add ?_ ?_)
  · rw [root_symm]
    exact deep_step h hb hr s V.2.le
  have f (x : Cell → G) : deep R K r V x - C V x = ∑ γ : Γ, p •
      (R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => V) r x) -
        R.ρ (track (height (2*K) r γ.1 γ.2) (depth K r V γ.2) r x)) := by
    simp only [smul_sub,Finset.sum_sub_distrib,deep,C,p,Γ]
  simp only [f]
  exact root_avg (by positivity) p0
    (fun γ => (cρ.comp (track_cont _ _ _)).sub (cρ.comp (track_cont _ _ _)))
    fun γ => deep_near h hb.le hr γ.1 γ.2 V.2

/-- Some staircase is close to the mean of the staircases. -/
theorem some_flat (h : Limit R ν β P) (hb : 0 < β) (hr : 4 * 2^(2*K) ≤ r) :
    ∃ γ : Fin (2^(2*K)) × Fin (2^(2*K)), √2 * root P (fun x =>
      R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => 0) r x) - deep R K r 0 x) ≤
        √(2*Fintype.card N) * (√(lack R P r (2^(2*K))) + 4 * √(lack R P (2^(2*K)) (2^(2*K))) +
          4 * ∑ j ∈ Finset.Ico 1 (2*K), side R P j) := by
  have hp := h.prob
  exact near_mean (u := fun (γ : Fin (2^(2*K)) × Fin (2^(2*K))) x =>
    R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => 0) r x))
    (fun γ => R.cont.comp (track_cont _ _ _)) (flat_pairs h hb.le hr)

/-- Some route of constant height is close to the mean of the routes. -/
theorem some_hat (h : Limit R ν β P) (hb : 0 < β) (hr : 4 * 2^(2*K) ≤ r)
    (s : 4 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) : ∃ S < 2^(2*K),
    √2 * root P (fun x => R.ρ (hol (hat r S) x) - average R
      (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹) (wide K r) x) ≤
      √(2*Fintype.card N) * (√(lack R P r (2^(2*K))) + 9.7 * √(lack R P (2^(2*K)) (2^(2*K))) +
        15.4 * ∑ j ∈ Finset.Ico 1 (2*K), side R P j +
        √(2 * Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * 2^K * (r/4^K + 8*K))) := by
  have hp := h.prob
  obtain ⟨γ,x2⟩ := some_flat (K := K) (r := r) h hb hr
  refine ⟨γ.1,γ.1.2,?_⟩
  have fw := flat_wide (K := K) h hb hr s
  have x1 := hat_near h hb.le hr γ.1.2 γ.2
  rw [far_symm] at x1
  have cA : Continuous (average R (fun _ =>
      (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹) (wide (K := K) r)) :=
    average_cont R _ _
  have cH : Continuous fun x : Cell → G => R.ρ (hol (hat r γ.1) x) := R.cont.comp (hol_cont _)
  have cu : Continuous fun x : Cell → G =>
      R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => 0) r x) := R.cont.comp (track_cont _ _ _)
  have t1 := root_tri (P := P) cH cu cA
  have t2 := root_tri (P := P) cu (deep_cont (R := R) (K := K) (r := r) 0) cA
  have e : far R P (slab 0 r γ.1 0) (track (height (2*K) r γ.1 γ.2) (fun _ => 0) r) =
      root P (fun x => R.ρ (hol (hat r γ.1) x) -
        R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => 0) r x)) := by
    simp only [hol_hat,far]
  rw [e] at x1
  have x3 : √2 * √(2^K * (2 * Fintype.card N *
      (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (r/4^K + 8*K)))) =
        √(2*Fintype.card N) *
          √(2 * Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * 2^K * (r/4^K + 8*K)) := by
    rw [← Real.sqrt_mul (by norm_num),← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have two : √2 ≤ 1.42 := by
    rw [show (1.42:ℝ) = √(1.42^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have m0 : 0 ≤ √(2*Fintype.card N) * √(lack R P (2^(2*K)) (2^(2*K))) := by positivity
  have σ0 : 0 ≤ √(2*Fintype.card N) * ∑ j ∈ Finset.Ico 1 (2*K), side R P j :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  generalize root P (fun x => R.ρ (hol (hat r γ.1) x) - average R (fun _ =>
      (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹) (wide K r) x) = q1 at t1 ⊢
  generalize root P (fun x => R.ρ (hol (hat r γ.1) x) -
    R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => 0) r x)) = q2 at t1 x1
  generalize root P (fun x => R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => 0) r x) -
    average R (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹)
      (wide K r) x) = q3 at t1 t2
  generalize root P (fun x => R.ρ (track (height (2*K) r γ.1 γ.2) (fun _ => 0) r x) -
    deep R K r 0 x) = q4 at x2 t2
  generalize root P (fun x => deep R K r 0 x - average R (fun _ =>
      (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹) (wide K r) x) = q5 at t2 fw
  generalize √(2^K * (2 * Fintype.card N *
      (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (r/4^K + 8*K)))) = q6 at x3 fw
  generalize √(2 * Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * 2^K * (r/4^K + 8*K)) = q7 at x3 ⊢
  generalize √(lack R P (2^(2*K)) (2^(2*K))) = m at *
  generalize ∑ j ∈ Finset.Ico 1 (2*K), side R P j = σ at *
  generalize √(2*Fintype.card N : ℝ) = c at *
  generalize √(lack R P r (2^(2*K))) = a at *
  have y : q1 ≤ 4*(c*m) + 8*(c*σ) + q4 + q6 := by linarith only [t1,t2,x1,fw]
  have z := mul_le_mul_of_nonneg_left y (Real.sqrt_nonneg 2)
  have w1 := mul_le_mul_of_nonneg_right two (show 0 ≤ 4*(c*m) + 8*(c*σ) by positivity)
  linarith only [z,w1,x2,x3,m0,σ0]

/-- **All facts used in `math.WilsonScaleSum`.** -/
theorem _root_.Theory.WilsonVacuum.Limit.spread (h : Limit R ν β P) (hb : 0 < β) :
    WilsonScaleSum.Spread ((Fintype.card N : ℝ)^2/β) (lack R P) where
  pos := (h.loss hb).pos
  left := (h.loss hb).left
  right := (h.loss hb).right
  linear := (h.loss hb).linear
  one := (h.loss hb).one
  split K r T hr wT hT s := by
    have hp := h.prob
    have f : 4^K = 2^(2*K) := by rw [pow_mul]; norm_num
    rw [f] at hr wT ⊢
    have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have c0 : 0 < √(2*Fintype.card N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨S,hS,near⟩ := some_hat (K := K) h hb (by omega) s
    let l' (γ : Option (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K))) := γ.elim (hat r S) (wide K r)
    have hE : ∀ e ∈ links l', e.1 0 = 0 ∧ e.2 ≠ 0 := by
      intro e he
      obtain ⟨γ,_,q⟩ := Finset.mem_biUnion.mp he
      rw [names,List.mem_toFinset] at q
      rcases γ with _ | γ
      · exact hat_base q
      exact walk_base q
    have cA := average_charged R hE (site_time 0 0 0) (site_time r 0 0)
      (fun _ => (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹)
      (l := wide K r) wide_route fun γ a ha => mem_links (some γ) ha
    have cH := route_charged (R := R) hE (site_time 0 0 0) (site_time r 0 0) (hat_route r S)
      fun a ha => mem_links none ha
    have co := compare cH cA h hb.le T
    have d := hat_drift h r S T
    have g := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (lack_mono h hb.le (le_refl T) hS.le)) c0.le
    have st := wide_step (K := K) h hb hr s
    have u : √(T * drift P (average R (fun _ =>
        (Fintype.card (Fin (2^(2*K)) × Fin (2^(2*K)) × Fin (2^K)) : ℝ)⁻¹) (wide K r)) 1) ≤
          √(2*Fintype.card N) * √(Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * T * (84 + r/8^K)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left st (Nat.cast_nonneg T)).trans_eq ?_)
      ring
    change √2 * root P ((fun x => R.ρ (hol (hat r S) x)) - average R _ (wide K r)) ≤ _ at near
    have m0 := Real.sqrt_nonneg (lack R P (2^(2*K)) (2^(2*K)))
    have σ0 : 0 ≤ ∑ j ∈ Finset.Ico 1 (2*K), side R P j :=
      Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
    have m1 := mul_nonneg c0.le m0
    have σ1 := mul_nonneg c0.le σ0
    refine le_of_mul_le_mul_left ?_ c0
    change _ ≤ √(2*Fintype.card N) * (√(lack R P r (2^(2*K))) + 2 * √(lack R P T (2^(2*K))) +
      10 * √(lack R P (2^(2*K)) (2^(2*K))) + 16 * ∑ j ∈ Finset.Ico 1 (2*K), side R P j + _ + _)
    linarith only [co,d,g,u,near,m1,σ1]

end

end
end Theory.WilsonTwoScales
