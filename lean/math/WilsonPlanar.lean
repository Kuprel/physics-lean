import math.WilsonFar
import math.WilsonScaleLog

/-!
# The comparison of two scales in every dimension

The proof of `math.WilsonTension` compares the straight line with the mean of random staircases and
loses a factor √2 at each scale. Here a staircase is compared with the mean of all staircases:

* The mean square distance of a random vector from the mean is half the mean square distance of two
  independent copies (`pair_sum`). The distance of two staircases is the loss of one loop at the
  smaller scale (`flat_pairs`).
* The drift in time is a quadratic form. So the mean of the drifts of the staircases is the drift of
  the mean, which is small, plus the mean of the drifts of the deviations from the mean
  (`family_drift`).
* A staircase is close to the route of constant height which goes up at the first column and down at
  the last one, and this route has almost the drift of a straight line (`hat_drift`).

`Limit.planar` collects this in the form used in `math.WilsonScaleLog`.
-/

set_option autoImplicit false

namespace Theory.WilsonPlanar
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonWords Theory.WilsonPathStep Theory.WilsonStairs
open Theory.WilsonTension Theory.WilsonRoutes Theory.WilsonFar
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

variable [Extra]

/-! ## The distance from the mean -/

omit [Extra] in
theorem pair_sum {F I : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype I]
    [Nonempty I] (u : I → F) : ∑ i, ‖u i - ∑ j, (Fintype.card I : ℝ)⁻¹ • u j‖^2 =
      (2 * Fintype.card I : ℝ)⁻¹ * ∑ i, ∑ j, ‖u i - u j‖^2 := by
  have n0 : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set n : ℝ := (Fintype.card I : ℝ)
  set a := ∑ j, u j with ha
  have s : ∑ i, ⟪u i,a⟫_ℝ = ‖a‖^2 := by rw [← sum_inner,real_inner_self_eq_norm_sq]
  have t (i : I) : ∑ j, ⟪u i,u j⟫_ℝ = ⟪u i,a⟫_ℝ := by rw [ha,inner_sum]
  have c (b : ℝ) : ∑ _i : I, b = n * b := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have e1 : ∑ i, ‖u i - n⁻¹ • a‖^2 = ∑ i, ‖u i‖^2 - n⁻¹ * ‖a‖^2 := by
    simp only [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,c,← Finset.mul_sum,← Finset.mul_sum,s]
    field_simp
    ring
  have e2 : ∑ i, ∑ j, ‖u i - u j‖^2 = 2 * n * ∑ i, ‖u i‖^2 - 2 * ‖a‖^2 := by
    simp only [norm_sub_sq_real]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,t,s,c]
    ring
  rw [← Finset.smul_sum,e1,e2]
  field_simp

omit [Extra] in
theorem mean_sum {F I : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype I]
    [Nonempty I] (u : I → F) : ∑ i, ‖u i‖^2 =
      Fintype.card I * ‖∑ j, (Fintype.card I : ℝ)⁻¹ • u j‖^2 +
        ∑ i, ‖u i - ∑ j, (Fintype.card I : ℝ)⁻¹ • u j‖^2 := by
  have n0 : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.smul_sum]
  set a := ∑ j, u j with ha
  have s : ∑ i, ⟪u i,a⟫_ℝ = ‖a‖^2 := by rw [← sum_inner,real_inner_self_eq_norm_sq]
  simp only [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,s]
  field_simp
  ring

section
variable {Ω F : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Extra] in
/-- The mean square distance from the mean, when all members are close to each other. -/
theorem mean_dist {I : Type} [Fintype I] [Nonempty I] {u : I → Ω → F} (hu : ∀ i, Continuous (u i))
    {D : ℝ} (h : ∀ i j, root P (fun x => u i x - u j x) ≤ D) :
    ∑ i, ∫ x, ‖u i x - ∑ j, (Fintype.card I : ℝ)⁻¹ • u j x‖^2 ∂P ≤ ∑ _i : I, D^2/2 := by
  have n0 : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have q (i j : I) : ∫ x, ‖u i x - u j x‖^2 ∂P ≤ D^2 := by
    have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i j) 2
    rwa [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at a
  have cm : Continuous fun x => ∑ j, (Fintype.card I : ℝ)⁻¹ • u j x :=
    continuous_finsetSum _ fun j _ => (hu j).const_smul _
  have c1 (i : I) : Continuous fun x => ‖u i x - ∑ j, (Fintype.card I : ℝ)⁻¹ • u j x‖^2 :=
    ((hu i).sub cm).norm.pow 2
  have c2 (i j : I) : Continuous fun x => ‖u i x - u j x‖^2 := ((hu i).sub (hu j)).norm.pow 2
  rw [← integral_finsetSum _ fun i _ => real_int (c1 i)]
  simp only [pair_sum]
  rw [integral_const_mul,integral_finsetSum _ fun i _ => real_int
    (continuous_finsetSum _ fun j _ => c2 i j)]
  have a : ∑ i, ∫ x, ∑ j, ‖u i x - u j x‖^2 ∂P ≤ ∑ _i : I, ∑ _j : I, D^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => real_int (c2 i j)]
    exact Finset.sum_le_sum fun j _ => q i j
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

omit [Extra] in
/-- One member of a family is close to the mean of the family. -/
theorem near_mean {I : Type} [Fintype I] [Nonempty I] {u : I → Ω → F} (hu : ∀ i, Continuous (u i))
    {D : ℝ} (h : ∀ i j, root P (fun x => u i x - u j x) ≤ D) :
    ∃ i, √2 * root P (fun x => u i x - ∑ j, (Fintype.card I : ℝ)⁻¹ • u j x) ≤ D := by
  have d0 : 0 ≤ D := (Real.sqrt_nonneg _).trans (h (Classical.arbitrary I) (Classical.arbitrary I))
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (mean_dist hu h)
  refine ⟨i,?_⟩
  rw [root,← Real.sqrt_mul (by norm_num),← Real.sqrt_sq d0]
  exact Real.sqrt_le_sqrt (by linarith only [hi])

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-! ## The route of constant height -/

/-- Up at the first column, along the columns at height s, and down at the last column. -/
def hat (r s : ℕ) : List Step :=
  lift 2 (site 0 0 0) s ++ (lift 1 (site 0 s 0) r ++ drop 2 (site r 0 0) s)

theorem hat_route (r s : ℕ) : Route (site 0 0 0) (hat r s) (site r 0 0) := by
  have a := lift_route 2 (site 0 0 0) s
  have b := lift_route 1 (site 0 s 0) r
  have c := drop_route 2 (site r 0 0) s
  rw [site_up,zero_add] at a c
  rw [site_right,zero_add] at b
  exact a.append (b.append c)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem hol_hat (r s : ℕ) (x : Cell → G) : hol (hat r s) x = slab 0 r s 0 x := by
  rw [hat,hol_append,hol_append,hol_lift,hol_lift,hol_drop,slab,rope,rope,zero_add]
  simp only [path,one_mul,mul_assoc]

theorem hat_base {r s : ℕ} {e : Cell} (h : e ∈ (hat r s).map Prod.fst) : e.1 0 = 0 ∧ e.2 ≠ 0 := by
  rw [hat,List.map_append,List.map_append,List.mem_append,List.mem_append] at h
  rcases h with h | h | h
  · obtain ⟨i,_,rfl⟩ := mem_lift h
    rw [site_up]
    dsimp only
    exact ⟨site_flat _ _,axis20⟩
  · obtain ⟨i,_,rfl⟩ := mem_lift h
    rw [site_right]
    dsimp only
    exact ⟨site_flat _ _,axis10⟩
  obtain ⟨i,_,rfl⟩ := mem_drop h
  rw [site_up]
  dsimp only
  exact ⟨site_flat _ _,axis20⟩

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Nonempty N] in
theorem route_charged {E : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) {u v : Axis → ℤ}
    (hu : u 0 = 0) (hv : v 0 = 0) {l : List Step} (r : Route u l v) (s : ∀ a ∈ l, a.1 ∈ E) :
    Charged R E u v fun x => R.ρ (hol l x) := by
  have c := average_charged R hE hu hv (fun _ : Unit => 1) (l := fun _ => l) (fun _ => r) fun _ => s
  have e : average R (fun _ : Unit => 1) (fun _ => l) = fun x => R.ρ (hol l x) := by
    funext x
    simp [WilsonPathStep.average]
  rwa [e] at c

/-- A straight line moves in time by a rectangular loop. -/
theorem line_far (h : Limit R ν β P) {j : Axis} (hj : j ≠ 0) (p : Axis → ℤ) (n T : ℕ) :
    far R P (fun x => path j p n (carry T x)) (path j p n) =
      √(2*Fintype.card N) * √(lack R P n T) :=
  far_loop h hj p n T fun x => ⟨1,by rw [carry,path_regauge,path_shift,loop]; group⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]
  [Nonempty N] in
theorem far_inv (F K : (Cell → G) → G) : far R P (fun x => (F x)⁻¹) (fun x => (K x)⁻¹) = far R P F K := by
  simp only [far,root,norm_inv_sub]

/-- The change of the route of constant height in time, from below. -/
theorem hat_drift (h : Limit R ν β P) (r s T : ℕ) : √(2*Fintype.card N) * √(lack R P r T) ≤
    √(drift P (fun x => R.ρ (hol (hat r s) x)) T) +
      2 * (√(2*Fintype.card N) * √(lack R P T s)) := by
  have hp := h.prob
  have cc := carry_cont (G := G) T
  let A : (Cell → G) → G := path 2 (site 0 0 0) s
  let L : (Cell → G) → G := path 1 (site 0 s 0) r
  let B : (Cell → G) → G := path 2 (site r 0 0) s
  let H : (Cell → G) → G := slab 0 r s 0
  have cA : Continuous A := path_cont _ _ _
  have cB : Continuous B := path_cont _ _ _
  have cH : Continuous H := slab_cont _ _ _ _
  have e (x : Cell → G) : L x = (A x)⁻¹ * H x * B x := by
    simp only [A,L,B,H,slab,rope,path,one_mul,zero_add]
    group
  have l := line_far h (j := 1) axis10 (site 0 s 0) r T
  have a := line_far h (j := 2) axis20 (site 0 0 0) s T
  have b := line_far h (j := 2) axis20 (site r 0 0) s T
  have sy : lack R P s T = lack R P T s := by rw [lack,h.mean_symm,lack]
  rw [sy] at a b
  have t1 := far_mul (R := R) (P := P) (F := fun x => (A (carry T x))⁻¹ * H (carry T x))
    (F' := fun x => B (carry T x)) (K := fun x => (A x)⁻¹ * H x) (K' := B)
    ((cA.comp cc).inv.mul (cH.comp cc)) (cB.comp cc) (cA.inv.mul cH) cB
  have t2 := far_mul (R := R) (P := P) (F := fun x => (A (carry T x))⁻¹)
    (F' := fun x => H (carry T x)) (K := fun x => (A x)⁻¹) (K' := H)
    (cA.comp cc).inv (cH.comp cc) cA.inv cH
  rw [far_inv] at t2
  have o : far R P (fun x => L (carry T x)) L =
      far R P (fun x => (A (carry T x))⁻¹ * H (carry T x) * B (carry T x))
        (fun x => (A x)⁻¹ * H x * B x) := by
    simp only [far,e]
  have d : √(drift P (fun x => R.ρ (hol (hat r s) x)) T) = far R P (fun x => H (carry T x)) H := by
    simp only [drift,hol_hat,far,root,H]
  rw [d]
  change far R P (fun x => L (carry T x)) L = _ at l
  change far R P (fun x => A (carry T x)) A = _ at a
  change far R P (fun x => B (carry T x)) B = _ at b
  linarith only [l,a,b,t1,t2,o]

/-! ## One step in time -/

/-- The one-step bound for the mean of a family with few common links. -/
theorem family_step (h : Limit R ν β P) (hb : 0 < β) {Γ : Type} [Fintype Γ] [Nonempty Γ]
    {l : Γ → List Step} {u v : Axis → ℤ} (hu : u 0 = 0) (hv : v 0 = 0) (r : ∀ γ, Route u (l γ) v)
    (n : ∀ γ, ((l γ).map Prod.fst).Nodup)
    (b : ∀ γ, ∀ e ∈ (l γ).map Prod.fst, e.1 0 = 0 ∧ e.2 ≠ 0) {M B : ℝ}
    (hM : ∀ γ δ, ((common (l γ) (l δ)).card : ℝ) ≤ M)
    (hB : ∀ γ, ∑ δ, ((common (l γ) (l δ)).card : ℝ) ≤ Fintype.card Γ * B)
    (small : 2 * ((Fintype.card N : ℝ)^2/β) * M ≤ 1) :
    drift P (average R (fun _ => (Fintype.card Γ : ℝ)⁻¹) l) 1 ≤
      2 * Fintype.card N * (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * B) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have k : 2*(Fintype.card N : ℝ)/(β/Fintype.card N) = 2 * ((Fintype.card N : ℝ)^2/β) := by
    field_simp
  have o := overlap_le (N := N) (b := β/Fintype.card N) (by positivity) hM hB (by rwa [k])
  have s := h.average_step hb (E := links l) (fun e he => by
      obtain ⟨γ,_,q⟩ := Finset.mem_biUnion.mp he
      exact b γ e (by rwa [names,List.mem_toFinset] at q)) hu hv
    (p := fun _ => (Fintype.card Γ : ℝ)⁻¹) (fun _ => by positivity) (l := l) r
    (fun γ a ha => mem_links γ ha) n
  rw [k] at o
  have q := s.trans (mul_le_mul_of_nonneg_left o n0.le)
  linarith only [q]

/-- The mean over a family of the drift is the drift of the mean plus the mean of the drifts of the
deviations. So some member drifts at most as much as the mean, up to the distances in the family. -/
theorem family_drift (h : Limit R ν β P) (hb : 0 ≤ β) {Γ : Type} [Fintype Γ] [Nonempty Γ]
    {l : Γ → List Step} {u v : Axis → ℤ} (hu : u 0 = 0) (hv : v 0 = 0) (r : ∀ γ, Route u (l γ) v)
    (b : ∀ γ, ∀ e ∈ (l γ).map Prod.fst, e.1 0 = 0 ∧ e.2 ≠ 0) {D : ℝ}
    (hD : ∀ γ δ, root P (fun x => R.ρ (hol (l γ) x) - R.ρ (hol (l δ) x)) ≤ D) (n : ℕ) :
    ∃ γ, drift P (fun x => R.ρ (hol (l γ) x)) n ≤
      drift P (average R (fun _ => (Fintype.card Γ : ℝ)⁻¹) l) n + D^2 := by
  have hp := h.prob
  have cc := carry_cont (G := G) n
  have n0 : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let w (γ : Γ) (x : Cell → G) : Matrix N N ℂ := R.ρ (hol (l γ) x)
  set A := average R (fun _ => (Fintype.card Γ : ℝ)⁻¹) l with hA
  have eA (x : Cell → G) : A x = ∑ j, (Fintype.card Γ : ℝ)⁻¹ • w j x := rfl
  have hE : ∀ e ∈ links l, e.1 0 = 0 ∧ e.2 ≠ 0 := fun e he => by
    obtain ⟨γ,_,q⟩ := Finset.mem_biUnion.mp he
    exact b γ e (by rwa [names,List.mem_toFinset] at q)
  have kA : Charged R (links l) u v A := average_charged R hE hu hv _ r fun γ a ha => mem_links γ ha
  have kw (γ : Γ) : Charged R (links l) u v (w γ) :=
    route_charged hE hu hv (r γ) fun a ha => mem_links γ ha
  have dev (γ : Γ) : drift P (w γ - A) n ≤ 2 * ∫ x, ‖w γ x - A x‖^2 ∂P := by
    have k := Charged.sub (kw γ) kA
    have z : corr P (w γ - A) 0 = ∫ x, ‖w γ x - A x‖^2 ∂P := by
      simp only [corr,carry_zero,real_inner_self_eq_norm_sq,Pi.sub_apply]
    rw [drift_eq k h,← z]
    linarith only [(k.form h hb).nonneg n]
  have point (x : Cell → G) : ∑ γ, ‖w γ (carry n x) - w γ x‖^2 =
      Fintype.card Γ * ‖A (carry n x) - A x‖^2 +
        ∑ γ, ‖(w γ - A) (carry n x) - (w γ - A) x‖^2 := by
    have m := mean_sum fun γ => w γ (carry n x) - w γ x
    have e : ∑ j, (Fintype.card Γ : ℝ)⁻¹ • (w j (carry n x) - w j x) = A (carry n x) - A x := by
      simp only [eA,smul_sub,Finset.sum_sub_distrib]
    rw [e] at m
    rw [m]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm]
  have ca := kA.cont
  have cw (γ : Γ) := (kw γ).cont
  have c1 (γ : Γ) : Continuous fun x => ‖w γ (carry n x) - w γ x‖^2 :=
    (((cw γ).comp cc).sub (cw γ)).norm.pow 2
  have c2 : Continuous fun x => ‖A (carry n x) - A x‖^2 := ((ca.comp cc).sub ca).norm.pow 2
  have c3 (γ : Γ) : Continuous fun x => ‖(w γ - A) (carry n x) - (w γ - A) x‖^2 :=
    ((((cw γ).sub ca).comp cc).sub ((cw γ).sub ca)).norm.pow 2
  have total : ∑ γ, drift P (w γ) n = Fintype.card Γ * drift P A n + ∑ γ, drift P (w γ - A) n := by
    unfold drift
    rw [← integral_finsetSum _ fun γ _ => real_int (c1 γ),
      ← integral_finsetSum _ fun γ _ => real_int (c3 γ),← integral_const_mul,
      ← integral_add ((real_int c2).const_mul _)
        (real_int (continuous_finsetSum _ fun γ _ => c3 γ))]
    exact integral_congr_ae (Filter.Eventually.of_forall point)
  have near := mean_dist (P := P) cw hD
  have le : ∑ γ, drift P (w γ) n ≤ ∑ _γ : Γ, (drift P A n + D^2) := by
    rw [total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add]
    refine add_le_add le_rfl ((Finset.sum_le_sum fun γ _ => dev γ).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left near (by norm_num)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  obtain ⟨γ,_,q⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty le
  exact ⟨γ,q⟩

/-! ## The staircases in a plane -/

variable (J r : ℕ)

/-- The staircases in a plane. -/
def flat (γ : Fin (2^J) × Fin (2^J)) : List Step := WilsonStaircase.stair (height J r γ.1 γ.2) r

instance : Nonempty (Fin (2^J) × Fin (2^J)) := ⟨(⟨0,by positivity⟩,⟨0,by positivity⟩)⟩

variable {J r}

theorem flat_route (γ : Fin (2^J) × Fin (2^J)) :
    Route (WilsonStaircase.spot 0 0) (flat J r γ) (WilsonStaircase.spot r 0) := by
  have q := WilsonStaircase.stair_route (height J r γ.1 γ.2) r
  rwa [height_zero,height_end] at q

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem hol_flat (γ : Fin (2^J) × Fin (2^J)) (x : Cell → G) :
    hol (flat J r γ) x = track (height J r γ.1 γ.2) (fun _ => 0) r x := by
  rw [flat,WilsonStaircase.hol_stair,height_zero,height_end,WilsonStaircase.rise_zero,
    WilsonStaircase.rise_zero,inv_one,one_mul,mul_one,track_stair]

theorem flat_step (h : Limit R ν β P) (hb : 0 < β) (hr : 4 * 2^J ≤ r)
    (s : 4 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) :
    drift P (average R (fun _ => (Fintype.card (Fin (2^J) × Fin (2^J)) : ℝ)⁻¹) (flat J r)) 1 ≤
      2 * Fintype.card N * (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (r/2^J + 4*J)) := by
  refine family_step h hb (WilsonStaircase.spot_time 0 0) (WilsonStaircase.spot_time r 0) flat_route
    (fun γ => WilsonStaircase.stair_nodup _ r) (fun γ e he => WilsonStaircase.stair_base he)
    (M := 2*r) (fun γ δ => ?_) (fun γ => ?_) (by linarith only [s])
  · exact_mod_cast (WilsonStaircase.common_stair _ _ r).trans (shared_le hr γ.1 γ.2 _)
  have a : ∑ δ, (common (flat J r γ) (flat J r δ)).card ≤ 2^J * r + 2^J * (2^J * (4*J)) := by
    refine le_trans (Finset.sum_le_sum fun δ _ => WilsonStaircase.common_stair _ _ r) ?_
    refine le_trans (le_of_eq ?_) (shared_sum hr γ.1 γ.2)
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_range fun T => ∑ V ∈ Finset.range (2^J),
      shared r (height J r γ.1 γ.2) (height J r T V)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_range fun V => shared r (height J r γ.1 γ.2) (height J r T V)]
  have b : (∑ δ, ((common (flat J r γ) (flat J r δ)).card : ℝ)) ≤
      2^J * r + 2^J * (2^J * (4*J)) := by exact_mod_cast a
  refine b.trans_eq ?_
  have c : (Fintype.card (Fin (2^J) × Fin (2^J)) : ℝ) = 2^J * 2^J := by simp
  rw [c]
  field_simp

/-- All staircases are close to each other. -/
theorem flat_pairs (h : Limit R ν β P) (hb : 0 ≤ β) (hr : 4 * 2^J ≤ r)
    (γ δ : Fin (2^J) × Fin (2^J)) : far R P (track (height J r γ.1 γ.2) (fun _ => 0) r)
      (track (height J r δ.1 δ.2) (fun _ => 0) r) ≤ √(2*Fintype.card N) *
        (√(lack R P r (2^J)) + 4 * √(lack R P (2^J) (2^J)) +
          4 * ∑ j ∈ Finset.Ico 1 J, side R P j) := by
  have hp := h.prob
  have a := hat_near h hb hr γ.1.2 γ.2
  have b := hat_near h hb hr δ.1.2 δ.2
  rw [far_symm] at b
  have d := slab_two h hb 0 r 0 γ.1.2.le δ.1.2.le
  have t1 := far_tri (R := R) (P := P)
    (track_cont (height J r γ.1 γ.2) (fun _ => 0) r) (slab_cont 0 r γ.1 0)
    (track_cont (height J r δ.1 δ.2) (fun _ => 0) r)
  have t2 := far_tri (R := R) (P := P) (slab_cont 0 r γ.1 0) (slab_cont 0 r δ.1 0)
    (track_cont (height J r δ.1 δ.2) (fun _ => 0) r)
  linarith only [a,b,d,t1,t2]

/-- **All facts used in `math.WilsonScaleLog`.** -/
theorem _root_.Theory.WilsonVacuum.Limit.planar (h : Limit R ν β P) (hb : 0 < β) :
    WilsonScaleLog.Planar ((Fintype.card N : ℝ)^2/β) (lack R P) where
  pos := (h.loss hb).pos
  left := (h.loss hb).left
  right := (h.loss hb).right
  linear := (h.loss hb).linear
  one := (h.loss hb).one
  split J r T hr hT s := by
    have hp := h.prob
    have c0 : 0 < √(2*Fintype.card N : ℝ) := by
      have : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      exact Real.sqrt_pos.mpr (by positivity)
    have pairs (γ δ : Fin (2^J) × Fin (2^J)) :
        root P (fun x => R.ρ (hol (flat J r γ) x) - R.ρ (hol (flat J r δ) x)) ≤
          √(2*Fintype.card N) * (√(lack R P r (2^J)) + 4 * √(lack R P (2^J) (2^J)) +
            4 * ∑ j ∈ Finset.Ico 1 J, side R P j) := by
      simp only [hol_flat]
      exact flat_pairs h hb.le hr γ δ
    obtain ⟨γ,dr⟩ := family_drift h hb.le (WilsonStaircase.spot_time 0 0)
      (WilsonStaircase.spot_time r 0) flat_route (fun γ e he => WilsonStaircase.stair_base he) pairs T
    have hE : ∀ e ∈ names (hat r γ.1) ∪ names (flat J r γ), e.1 0 = 0 ∧ e.2 ≠ 0 := by
      intro e he
      rcases Finset.mem_union.mp he with q | q
      · exact hat_base (by rwa [names,List.mem_toFinset] at q)
      exact WilsonStaircase.stair_base (by rwa [names,List.mem_toFinset] at q)
    have hatr := hat_route r γ.1
    rw [site_spot,site_spot] at hatr
    have cH := route_charged (R := R) hE (WilsonStaircase.spot_time 0 0)
      (WilsonStaircase.spot_time r 0) hatr fun a ha => Finset.mem_union_left _ (by
        rw [names,List.mem_toFinset]; exact List.mem_map_of_mem ha)
    have cF := route_charged (R := R) hE (WilsonStaircase.spot_time 0 0)
      (WilsonStaircase.spot_time r 0) (flat_route γ) fun a ha => Finset.mem_union_right _ (by
        rw [names,List.mem_toFinset]; exact List.mem_map_of_mem ha)
    have near := drift_near cH cF h hb.le T
    have d := hat_drift h r γ.1 T
    have g := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (lack_mono h hb.le (le_refl T) γ.1.2.le)) c0.le
    have hn := hat_near h hb.le hr γ.1.2 γ.2
    rw [far_symm] at hn
    have e : root P ((fun x => R.ρ (hol (hat r γ.1) x)) - fun x => R.ρ (hol (flat J r γ) x)) =
        far R P (slab 0 r γ.1 0) (track (height J r γ.1 γ.2) (fun _ => 0) r) := by
      simp only [far,root,Pi.sub_apply,hol_hat,hol_flat]
    rw [e] at near
    have kA := average_charged R (E := links (flat J r)) (fun e he => by
        obtain ⟨γ,_,q⟩ := Finset.mem_biUnion.mp he
        exact WilsonStaircase.stair_base (by rwa [names,List.mem_toFinset] at q))
      (WilsonStaircase.spot_time 0 0) (WilsonStaircase.spot_time r 0)
      (fun _ => (Fintype.card (Fin (2^J) × Fin (2^J)) : ℝ)⁻¹) flat_route
      fun γ a ha => mem_links γ ha
    have st := flat_step (J := J) h hb hr s
    have lin : drift P (average R (fun _ => (Fintype.card (Fin (2^J) × Fin (2^J)) : ℝ)⁻¹)
        (flat J r)) T ≤ T * (2 * Fintype.card N *
          (Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * (r/2^J + 4*J))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left st (Nat.cast_nonneg T))
      rw [drift_eq kA h,drift_eq kA h]
      linarith only [(kA.form h hb.le).linear T]
    have sum := dr.trans (add_le_add lin le_rfl)
    have tip : WilsonScaleLog.tips (lack R P) J = √(lack R P (2^J) (2^J)) +
      ∑ j ∈ Finset.Ico 1 J, side R P j := rfl
    have main : √(drift P (fun x => R.ρ (hol (flat J r γ) x)) T) ≤ √(2*Fintype.card N) *
        √((√(lack R P r (2^J)) + 4 * WilsonScaleLog.tips (lack R P) J)^2 +
          Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * T * (r/2^J + 4*J)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt (sum.trans_eq ?_)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      rw [tip]
      ring
    have two : √2 ≤ 1.5 := by
      rw [show (1.5:ℝ) = √(1.5^2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have t0 : 0 ≤ √(2*Fintype.card N) * (2 * √(lack R P (2^J) (2^J)) +
        2 * ∑ j ∈ Finset.Ico 1 J, side R P j) :=
      mul_nonneg c0.le (add_nonneg (by positivity) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)))
    have n1 := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (2:ℝ))
    have n2 := mul_le_mul_of_nonneg_right two t0
    refine le_of_mul_le_mul_left ?_ c0
    rw [tip] at main ⊢
    linarith only [near,d,g,n1,n2,main]

end

end
end Theory.WilsonPlanar
