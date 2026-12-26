import math.WilsonRoutes

/-!
# Distances between routes

The distance of two holonomies F and K is the root of the mean of ‖ρ(F) - ρ(K)‖². If F K⁻¹ is
conjugate to a rectangular loop, then the square of the distance is 2N times the loss of this loop
(`far_loop`). Two routes over the same columns are compared piece by piece (`track_far`).

`hat_near`: a random staircase is close to the route of constant height which goes up at the first
column and down at the last one. The error comes from the ends of the route only.
-/

set_option autoImplicit false

namespace Theory.WilsonFar
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonWords Theory.WilsonPathStep Theory.WilsonStairs
open Theory.WilsonTension Theory.WilsonRoutes
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

variable [Extra]

/-! ## Mean square norms -/

section
variable {Ω F : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F]

omit [Extra] in
theorem root_plus {f g : Ω → F} (hf : Continuous f) (hg : Continuous g) :
    root P (fun x => f x + g x) ≤ root P f + root P g :=
  le_trans (Real.sqrt_le_sqrt (integral_mono (real_int (by fun_prop)) (real_int (by fun_prop))
    fun _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)) (root_add hf.norm hg.norm)

omit [Extra] in
theorem root_tri {a b c : Ω → F} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    root P (fun x => a x - c x) ≤ root P (fun x => a x - b x) + root P (fun x => b x - c x) := by
  have h := root_plus (P := P) (ha.sub hb) (hb.sub hc)
  have e : (fun x => (a - b) x + (b - c) x) = fun x => a x - c x := by
    funext x
    simp only [Pi.sub_apply,sub_add_sub_cancel]
  rw [e] at h
  exact h

omit [Extra] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] in
theorem root_symm (a b : Ω → F) : root P (fun x => a x - b x) = root P (fun x => b x - a x) := by
  simp only [root,norm_sub_rev]

omit [Extra] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] in
theorem root_same (a : Ω → F) : root P (fun x => a x - a x) = 0 := by simp [root]

omit [Extra] in
/-- The norm of a mean is at most the largest norm. -/
theorem root_avg [NormedSpace ℝ F] {I : Type} [Fintype I] {p D : ℝ} (hp : 0 ≤ p)
    (one : Fintype.card I * p = 1) {f : I → Ω → F} (hf : ∀ i, Continuous (f i))
    (h : ∀ i, root P (f i) ≤ D) : root P (fun x => ∑ i, p • f i x) ≤ D := by
  have a := root_le (P := P) Finset.univ (f := fun x => ∑ i, p • f i x)
    (g := fun i x => p * ‖f i x‖) (continuous_finsetSum _ fun i _ => (hf i).const_smul p)
    (fun i => continuous_const.mul (hf i).norm) fun x => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp])
  refine a.trans ?_
  have b (i : I) : √(∫ x, (p * ‖f i x‖)^2 ∂P) ≤ p * D := by
    simp only [mul_pow]
    rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp]
    exact mul_le_mul_of_nonneg_left (h i) hp
  refine (Finset.sum_le_sum fun i _ => b i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,one,one_mul]

end

/-! ## Continuity -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem rope_cont (c y z : ℕ) : Continuous (rope (G := G) c y z) :=
  (path_cont _ _ _).mul (path_cont _ _ _)

theorem slab_cont (a n y z : ℕ) : Continuous (slab (G := G) a n y z) :=
  ((rope_cont _ _ _).mul (path_cont _ _ _)).mul (rope_cont _ _ _).inv

theorem track_cont (y z : ℕ → ℕ) (n : ℕ) : Continuous (track (G := G) y z n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (((rope_cont _ _ _).mul (continuous_apply _)).mul (rope_cont _ _ _).inv)

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-! ## The distance of two holonomies -/

variable (R P) in
/-- The root of the mean of ‖ρ(F) - ρ(K)‖². -/
def far (F K : (Cell → G) → G) : ℝ := root P fun x => R.ρ (F x) - R.ρ (K x)

omit [IsTopologicalGroup G] [T2Space G] [Nonempty N] in
theorem far_tri [IsProbabilityMeasure P] {F K L : (Cell → G) → G} (hF : Continuous F)
    (hK : Continuous K) (hL : Continuous L) : far R P F L ≤ far R P F K + far R P K L :=
  root_tri (R.cont.comp hF) (R.cont.comp hK) (R.cont.comp hL)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]
  [Nonempty N] in
theorem far_symm (F K : (Cell → G) → G) : far R P F K = far R P K F := root_symm _ _

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]
  [Nonempty N] in
theorem far_same (F : (Cell → G) → G) : far R P F F = 0 := root_same _

omit [IsTopologicalGroup G] [T2Space G] [Nonempty N] in
theorem far_mul [IsProbabilityMeasure P] {F F' K K' : (Cell → G) → G} (hF : Continuous F)
    (hF' : Continuous F') (hK : Continuous K) (hK' : Continuous K') :
    far R P (fun x => F x * F' x) (fun x => K x * K' x) ≤ far R P F K + far R P F' K' := by
  have cρ := R.cont
  refine le_trans (Real.sqrt_le_sqrt (integral_mono (real_int ?_) (real_int ?_)
    fun x => pow_le_pow_left₀ (norm_nonneg _) (norm_mul_sub R _ _ _ _) 2))
      (root_add (P := P) ((cρ.comp hF).sub (cρ.comp hK)).norm ((cρ.comp hF').sub (cρ.comp hK')).norm)
  · simp only [map_mul]
    exact ((((cρ.comp hF).mul (cρ.comp hF')).sub ((cρ.comp hK).mul (cρ.comp hK'))).norm).pow 2
  exact (((cρ.comp hF).sub (cρ.comp hK)).norm.add ((cρ.comp hF').sub (cρ.comp hK')).norm).pow 2

/-- Two holonomies which differ by a rectangular loop. -/
theorem far_loop (h : Limit R ν β P) {F K : (Cell → G) → G} {a j : Axis} (hj : j ≠ a)
    (y : Axis → ℤ) (r T : ℕ) (e : ∀ x, ∃ g, F x * (K x)⁻¹ = g * loop a j y r T x * g⁻¹) :
    far R P F K = √(2*Fintype.card N) * √(lack R P r T) := by
  have hp := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Real.sqrt_mul (by positivity),far,root]
  congr 1
  have p (x : Cell → G) : ‖R.ρ (F x) - R.ρ (K x)‖^2 =
      2 * Fintype.card N * (1 - R.trace (loop a j y r T x)) := by
    obtain ⟨g,q⟩ := e x
    have c := cost_norm R (F x) (K x)
    rw [q,R.cyclic,inv_mul_cancel_left] at c
    rw [c]
    field_simp
  simp only [p]
  rw [mean_loss (loop_trace_cont _ _ _ _ _),h.any_loop hj]
  rfl

theorem lack_mono (h : Limit R ν β P) (hb : 0 ≤ β) {r r' T T' : ℕ} (a : r ≤ r') (b : T ≤ T') :
    lack R P r T ≤ lack R P r' T' := by
  have m := (mean_form h hb r').antitone (mean_le h r') b
  have n := (mean_form h hb T).antitone (mean_le h T) a
  rw [h.mean_symm T r,h.mean_symm T r'] at n
  unfold lack
  linarith only [m,n]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem lack_zero (h : Limit R ν β P) (r : ℕ) : lack R P r 0 = 0 := by
  rw [lack,mean_zero h,sub_self]

/-! ## Slabs -/

theorem slab_height (h : Limit R ν β P) (a n y z : ℕ) :
    far R P (slab a n y z) (slab a n 0 z) = √(2*Fintype.card N) * √(lack R P n y) :=
  far_loop h (a := 2) (j := 1) axis21.symm (site a 0 z) n y fun x =>
    ⟨path 3 (site a 0 0) z x,by rw [slab_down]; group⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The rectangle between two heights. -/
theorem slab_between (a n z s d : ℕ) (x : Cell → G) : slab a n (s+d) z x * (slab a n s z x)⁻¹ =
    rope a s z x * loop 2 1 (site a s z) n d x * (rope a s z x)⁻¹ := by
  have e (c : ℕ) : rope c (s+d) z x = rope c s z x * path 2 (site c s z) d x := by
    rw [rope,rope,path_add,site_up,zero_add,mul_assoc]
  rw [slab,slab,loop,site_up,site_right,e,e]
  group

theorem slab_two (h : Limit R ν β P) (hb : 0 ≤ β) (a n z : ℕ) {s s' w : ℕ} (hs : s ≤ w)
    (hs' : s' ≤ w) :
    far R P (slab a n s z) (slab a n s' z) ≤ √(2*Fintype.card N) * √(lack R P n w) := by
  have key (s d : ℕ) (hd : d ≤ w) : far R P (slab a n (s+d) z) (slab a n s z) ≤
      √(2*Fintype.card N) * √(lack R P n w) := by
    rw [far_loop h (a := 2) (j := 1) axis21.symm (site a s z) n d fun x =>
      ⟨rope a s z x,slab_between a n z s d x⟩]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lack_mono h hb le_rfl hd))
      (Real.sqrt_nonneg _)
  rcases le_total s' s with l | l
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    exact key s' d (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [far_symm]
  exact key s d (by omega)

/-! ## Routes piece by piece -/

omit [T2Space G] [Nonempty N] in
/-- Two routes which are constant on the same pieces. -/
theorem track_far [IsProbabilityMeasure P] {y z y' z' b s t s' t' : ℕ → ℕ} {m : ℕ} (b0 : b 0 = 0)
    (mono : ∀ i < m, b i ≤ b (i+1))
    (k : ∀ i < m, ∀ c, b i ≤ c → c < b (i+1) → y c = s i ∧ z c = t i)
    (k' : ∀ i < m, ∀ c, b i ≤ c → c < b (i+1) → y' c = s' i ∧ z' c = t' i) :
    far R P (track y z (b m)) (track y' z' (b m)) ≤ ∑ i ∈ Finset.range m,
      far R P (slab (b i) (b (i+1) - b i) (s i) (t i)) (slab (b i) (b (i+1) - b i) (s' i) (t' i)) := by
  induction m with
  | zero =>
    rw [b0,Finset.range_zero,Finset.sum_empty]
    exact (far_same _).le
  | succ m ih =>
    have e : b (m+1) = b m + (b (m+1) - b m) := by have := mono m (by omega); omega
    have p : track (G := G) y z (b (m+1)) =
        fun x => track y z (b m) x * slab (b m) (b (m+1) - b m) (s m) (t m) x := by
      funext x
      conv_lhs => rw [e]
      exact track_piece _ (fun c l r => k m (by omega) c l (by omega)) x
    have q : track (G := G) y' z' (b (m+1)) =
        fun x => track y' z' (b m) x * slab (b m) (b (m+1) - b m) (s' m) (t' m) x := by
      funext x
      conv_lhs => rw [e]
      exact track_piece _ (fun c l r => k' m (by omega) c l (by omega)) x
    rw [p,q,Finset.sum_range_succ]
    exact (far_mul (track_cont _ _ _) (slab_cont _ _ _ _) (track_cont _ _ _)
      (slab_cont _ _ _ _)).trans (add_le_add (ih (fun i hi => mono i (by omega))
        (fun i hi => k i (by omega)) fun i hi => k' i (by omega)) le_rfl)

/-! ## The ends of the routes -/

omit [Extra] in
theorem mark_upto {J r : ℕ} (hr : 4 * 2^J ≤ r) (U : ℕ) {i k : ℕ} (h : i ≤ k) (hk : k ≤ 2*J+1) :
    mark J r U i ≤ mark J r U k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases h.eq_or_lt with h | h
    · rw [h]
    exact (ih (by omega) (by omega)).trans (mark_mono hr U (by omega))

omit [Extra] in
theorem mark_first {J r : ℕ} (U : ℕ) : mark J r U J ≤ 2^J := by
  unfold mark
  split_ifs with a b
  · exact Nat.zero_le _
  · exact (place_top (by omega)).le
  · exact absurd le_rfl b
  exact absurd le_rfl b

omit [Extra] in
theorem mark_last {J r : ℕ} (U : ℕ) : r - mark J r U (J+1) ≤ 2^J := by
  unfold mark
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  split_ifs with a
  · have := place_top (U := U) (show 2*J-(J+1) < J by omega)
    omega
  rw [Nat.sub_self]
  exact Nat.zero_le _

/-- The value v on the middle piece and 0 on the other pieces. -/
def core (J r U v c : ℕ) : ℕ := if mark J r U J ≤ c ∧ c < mark J r U (J+1) then v else 0

omit [Extra] in
theorem core_level {J r : ℕ} (hr : 4 * 2^J ≤ r) (U v : ℕ) {i c : ℕ} (hi : i ≤ 2*J)
    (h : mark J r U i ≤ c) (h' : c < mark J r U (i+1)) :
    core J r U v c = if i = J then v else 0 := by
  unfold core
  rcases lt_trichotomy i J with a | a | a
  · have := mark_upto hr U (show i+1 ≤ J by omega) (by omega)
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · subst a
    rw [ite_eq_left ⟨h,h'⟩,ite_eq_left rfl]
  have := mark_upto hr U (show J+1 ≤ i by omega) (by omega)
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

omit [Extra] in
/-- A sum over the pieces, with a separate bound for the middle one. -/
theorem ends_sum {J : ℕ} {g W : ℕ → ℝ} {M : ℝ}
    (side : ∀ i ≤ 2*J, i ≠ J → g i ≤ if rank J i = 0 then 0 else W (rank J i)) (mid : g J ≤ M) :
    ∑ i ∈ Finset.range (2*J+1), g i ≤ M + 2 * ∑ j ∈ Finset.Ico 1 J, W j := by
  let w (j : ℕ) : ℝ := if j = 0 then 0 else W j
  have ws : ∑ j ∈ Finset.range J, w j = ∑ j ∈ Finset.Ico 1 J, W j := by
    rcases Nat.eq_zero_or_pos J with z | z
    · subst z; simp
    rw [Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot z]
    simp only [w,ite_true,zero_add]
    refine Finset.sum_congr rfl fun j hj => ite_eq_right ?_
    have := (Finset.mem_Ico.mp hj).1
    omega
  rw [show 2*J+1 = J + (J+1) by ring,Finset.sum_range_add,Finset.sum_range_succ',add_zero]
  have left : ∑ i ∈ Finset.range J, g i ≤ ∑ j ∈ Finset.range J, w j :=
    Finset.sum_le_sum fun i hi => by
      have hi := Finset.mem_range.mp hi
      have q := side i (by omega) (by omega)
      rwa [show rank J i = i by unfold rank; omega] at q
  have right : ∑ i ∈ Finset.range J, g (J+(i+1)) ≤ ∑ j ∈ Finset.range J, w j := by
    rw [← Finset.sum_range_reflect w J]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have q := side (J+(i+1)) (by omega) (by omega)
    rwa [show rank J (J+(i+1)) = J-1-i by unfold rank; omega] at q
  rw [ws] at left right
  linarith only [left,right,mid]

variable (R P) in
/-- The loss of a loop at the scale 2^j. -/
def side (j : ℕ) : ℝ := √(lack R P (2^(j+1)) (2^j))

theorem side_le (h : Limit R ν β P) (hb : 0 ≤ β) {J r : ℕ} (hr : 4 * 2^J ≤ r) (U : ℕ) {i s : ℕ}
    (hi : i ≤ 2*J) (ne : i ≠ J) (hs : s ≤ 2^(rank J i)) :
    √(lack R P (mark J r U (i+1) - mark J r U i) s) ≤ side R P (rank J i) :=
  Real.sqrt_le_sqrt (lack_mono h hb (mark_length hr U hi ne) hs)

omit [T2Space G] [Nonempty N] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
/-- Two routes which differ only near the ends, by at most n loops at each scale. -/
theorem ends_far (h : Limit R ν β P) {J r : ℕ} (hr : 4 * 2^J ≤ r) (U : ℕ)
    {y z y' z' s t s' t' : ℕ → ℕ} {n : ℝ}
    (k : ∀ i ≤ 2*J, ∀ c, mark J r U i ≤ c → c < mark J r U (i+1) → y c = s i ∧ z c = t i)
    (k' : ∀ i ≤ 2*J, ∀ c, mark J r U i ≤ c → c < mark J r U (i+1) → y' c = s' i ∧ z' c = t' i)
    (mid : s J = s' J ∧ t J = t' J)
    (ends : ∀ i ≤ 2*J, i ≠ J → far R P
      (slab (mark J r U i) (mark J r U (i+1) - mark J r U i) (s i) (t i))
      (slab (mark J r U i) (mark J r U (i+1) - mark J r U i) (s' i) (t' i)) ≤
        if rank J i = 0 then 0 else √(2*Fintype.card N) * (n * side R P (rank J i))) :
    far R P (track y z r) (track y' z' r) ≤
      √(2*Fintype.card N) * (2 * n * ∑ j ∈ Finset.Ico 1 J, side R P j) := by
  have hp := h.prob
  have a := track_far (R := R) (P := P) (b := mark J r U) (m := 2*J+1) (mark_zero J r U)
    (fun i hi => mark_mono hr U (by omega)) (fun i hi => k i (by omega)) fun i hi => k' i (by omega)
  rw [mark_end] at a
  refine a.trans ((ends_sum (M := 0) (W := fun j => √(2*Fintype.card N) * (n * side R P j))
    ends ?_).trans_eq ?_)
  · rw [mid.1,mid.2]
    exact (far_same _).le
  rw [← Finset.mul_sum,← Finset.mul_sum]
  ring

omit [T2Space G] [Nonempty N] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
/-- Two routes with the same middle piece and one slab at each end. -/
theorem block_far (h : Limit R ν β P) {J r : ℕ} (hr : 4 * 2^J ≤ r) (U : ℕ)
    {y z y' z' : ℕ → ℕ} {s t p q p' q' : ℕ} {D : ℝ}
    (k : ∀ c < r, y c = (if mark J r U J ≤ c ∧ c < mark J r U (J+1) then s else p) ∧
      z c = if mark J r U J ≤ c ∧ c < mark J r U (J+1) then t else q)
    (k' : ∀ c < r, y' c = (if mark J r U J ≤ c ∧ c < mark J r U (J+1) then s else p') ∧
      z' c = if mark J r U J ≤ c ∧ c < mark J r U (J+1) then t else q')
    (ends : ∀ a n, n ≤ 2^J → far R P (slab a n p q) (slab a n p' q') ≤ D) :
    far R P (track y z r) (track y' z' r) ≤ 2 * D := by
  have hp := h.prob
  have m1 := mark_upto hr U (show J ≤ J+1 by omega) (by omega)
  have m2 := mark_le hr U (J+1)
  let b (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then mark J r U J else
    if i = 2 then mark J r U (J+1) else r
  have a := track_far (R := R) (P := P) (b := b) (m := 3) rfl
    (s := fun i => if i = 1 then s else p) (t := fun i => if i = 1 then t else q)
    (s' := fun i => if i = 1 then s else p') (t' := fun i => if i = 1 then t else q')
    (fun i hi => by interval_cases i <;> simp [b,m1,m2])
    (y := y) (z := z) (y' := y') (z' := z')
    (fun i hi c l l' => by
      interval_cases i <;> simp only [b] at l l' <;> norm_num at l l' ⊢
      · have := k c (by omega)
        rwa [ite_eq_right (by omega),ite_eq_right (by omega)] at this
      · have := k c (by omega)
        rwa [ite_eq_left (by omega),ite_eq_left (by omega)] at this
      have := k c (by omega)
      rwa [ite_eq_right (by omega),ite_eq_right (by omega)] at this)
    (fun i hi c l l' => by
      interval_cases i <;> simp only [b] at l l' <;> norm_num at l l' ⊢
      · have := k' c (by omega)
        rwa [ite_eq_right (by omega),ite_eq_right (by omega)] at this
      · have := k' c (by omega)
        rwa [ite_eq_left (by omega),ite_eq_left (by omega)] at this
      have := k' c (by omega)
      rwa [ite_eq_right (by omega),ite_eq_right (by omega)] at this)
  refine a.trans ?_
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  have e1 := ends (b 0) (b 1 - b 0) (by simpa [b] using mark_first U)
  have e2 := ends (b 2) (b 3 - b 2) (by simpa [b] using mark_last U)
  have e3 := far_same (R := R) (P := P) (slab (b 1) (b 2 - b 1) s t)
  norm_num only at e1 e2 e3 ⊢
  simp only [ite_true,ite_false]
  linarith only [e1,e2,e3]

/-! ## The two comparisons -/

/-- A staircase is close to a route of constant height with vertical ends. -/
theorem hat_near (h : Limit R ν β P) (hb : 0 ≤ β) {J r : ℕ} (hr : 4 * 2^J ≤ r) {S : ℕ}
    (hS : S < 2^J) (U : ℕ) :
    far R P (track (height J r S U) (fun _ => 0) r) (slab 0 r S 0) ≤ √(2*Fintype.card N) *
      (2 * √(lack R P (2^J) (2^J)) + 2 * ∑ j ∈ Finset.Ico 1 J, side R P j) := by
  have hp := h.prob
  have c0 := Real.sqrt_nonneg (2*Fintype.card N : ℝ)
  have rJ : rank J J = J := by unfold rank; omega
  have a := ends_far h hr U (y := height J r S U) (z := fun _ => 0) (y' := core J r U S)
    (z' := fun _ => 0) (s := fun i => S % 2^(rank J i)) (t := fun _ => 0)
    (s' := fun i => if i = J then S else 0) (t' := fun _ => 0) (n := 1)
    (fun i hi c l l' => ⟨height_level hr S U hi l l',rfl⟩)
    (fun i hi c l l' => ⟨core_level hr U S hi l l',rfl⟩)
    ⟨by rw [rJ,ite_eq_left rfl,Nat.mod_eq_of_lt hS],rfl⟩ fun i hi ne => by
      rw [ite_eq_right ne,slab_height h]
      split_ifs with z
      · rw [z,pow_zero,Nat.mod_one,lack_zero h,Real.sqrt_zero,mul_zero]
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (side_le h hb hr U hi ne
        (Nat.mod_lt _ (by positivity)).le) c0
  have b := block_far h hr U (y := core J r U S) (z := fun _ => 0) (y' := fun _ => S)
    (z' := fun _ => 0) (s := S) (t := 0) (p := 0) (q := 0) (p' := S) (q' := 0)
    (D := √(2*Fintype.card N) * √(lack R P (2^J) (2^J)))
    (fun c _ => ⟨rfl,by simp⟩) (fun c _ => ⟨by simp,by simp⟩) fun a n hn => by
      rw [far_symm,slab_height h]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lack_mono h hb hn hS.le)) c0
  have e : track (G := G) (fun _ => S) (fun _ => 0) r = slab 0 r S 0 := funext (track_const S 0 r)
  rw [e] at b
  have t := far_tri (R := R) (P := P) (track_cont (height J r S U) (fun _ => 0) r)
    (track_cont (core J r U S) (fun _ => 0) r) (slab_cont 0 r S 0)
  linarith only [a,b,t]

end

end
end Theory.WilsonFar
