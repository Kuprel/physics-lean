import CheckPositive
import CheckNovember

/-!
# A sufficient three-separation test in the Wilson integrals

The two-copy law identifies the phase average of a product. The
three-copy law inserts the fixed earlier cluster and its adjoint.
Reflection positivity compares these two limits. This controls the
phase-averaged squared change by the unselected reflected square
of a single difference, with a constant depending only on the
earlier cluster.

A comparison at arbitrarily late physical separations would imply
the continuum gap. An alternative test measures the ordinary
variance after averaging all links of one open half. The inequalities
required in the tests remain explicit hypotheses.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Reflected
open Wilson Wilson.ObservablePhases Mirror
open scoped Classical

variable {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

section
open WilsonHankel

variable {u v : SeparatedWord C} {r : Raw C} {k : ℕ}

/-- Split a measured word relative to one time plane. The left part
is stored on the positive side by first taking its OS adjoint. -/
def SplitAt (D : WilsonData B C) (k : ℕ) (r : Raw C) (u : SeparatedWord C)
    (x : Raw C) : Prop :=
  x ∈ Future C ∧ u.val = shift k (reflected D r ++ x)

/-- A second copy carries the early cluster at the origin. -/
def carry (k : ℕ) (r : Raw C) (u : SeparatedWord C) (m : ℕ) :=
  r ++ shift (↑(m+k) : ℝ) u.val

theorem carry_future (k : ℕ) {r : Raw C} (hr : r ∈ Future C) (u : SeparatedWord C) :
    ∀ᶠ m in atTop, carry k r u m ∈ Future C := by
  let X := (r.map Prod.fst).toFinset
  let Y := (u.val.map Prod.fst).toFinset
  have a : ∀ᶠ m : ℕ in atTop, ∀ y ∈ Y, -time y < m := by
    apply (eventually_all_finset Y).mpr
    intro y _
    exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have b : ∀ᶠ m : ℕ in atTop, ∀ x ∈ X, ∀ y ∈ Y, time x - time y < m := by
    apply (eventually_all_finset X).mpr
    intro x _
    apply (eventually_all_finset Y).mpr
    intro y _
    exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [a,b] with m p q
  constructor
  · unfold Good carry
    rw [List.map_append,List.nodup_append']
    refine ⟨hr.1,Good.move (show Good u.val from u.property) _,?_⟩
    intro x hx hx'
    rw [shifted_points] at hx'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
    have t := q _ (List.mem_toFinset.mpr hx) _ (List.mem_toFinset.mpr hy)
    rw [shift_time,Nat.cast_add] at t
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro x hx
    rw [carry,List.map_append,List.mem_append,shifted_points] at hx
    rcases hx with v|v
    · exact hr.2 x v
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
    have t := p _ (List.mem_toFinset.mpr hy)
    rw [shift_time,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) k]

def center (D : WilsonData B C) (r : Raw C) (hr : r ∈ Future C) : SeparatedWord C :=
  ⟨reflected D r ++ r, disjoint_halves D hr hr⟩

def doubleTrain (D : WilsonData B C) (u v : SeparatedWord C) (m : ℕ) :=
  train D ![u,v] ![true,false] m

def tripleTrain (D : WilsonData B C) (u a v : SeparatedWord C) (m : ℕ) :=
  train D ![u,a,v] ![true,false,false] m

theorem double_eq (D : WilsonData B C) (u v : SeparatedWord C) (m : ℕ) :
    doubleTrain D u v m = reflected D u.val ++ shift m v.val := by
  simp [doubleTrain,train,List.ofFn_succ,shift,move,WilsonTime.along,timeAxis,
    show (EuclideanSpace.single 3 (0:ℝ) : Spacetime) = 0 by ext i; simp]

theorem triple_eq (D : WilsonData B C) (u a v : SeparatedWord C) (m : ℕ) :
    tripleTrain D u a v m =
      reflected D u.val ++ shift m a.val ++ shift (2*(m:ℝ)) v.val := by
  simp [tripleTrain,train,List.ofFn_succ,shift,move,WilsonTime.along,timeAxis,one_add_one_eq_two,
    show (EuclideanSpace.single 3 (0:ℝ) : Spacetime) = 0 by ext i; simp]

end

section
open WilsonHankel

variable {u v : SeparatedWord C} {r : Raw C} {k : ℕ}

variable {x y : Raw C} {m : ℕ}

theorem move_first (D : WilsonData B C) (h : SplitAt D k r v y)
    (u : SeparatedWord C) (m : ℕ) :
    shift (↑(m+k) : ℝ) (reflected D (carry k r u m) ++ y) = doubleTrain D u v m := by
  rw [double_eq,h.2,carry,reflected_append,reflect_shift,shift_append,shift_append,shift_shift,
    neg_add_cancel,shift_zero,shift_shift,List.append_assoc,← shift_append]
  rw [Nat.cast_add,add_comm (m:ℝ)]

theorem move_second (D : WilsonData B C) (h : SplitAt D k r u x)
    (v : SeparatedWord C) (m : ℕ) :
    shift (-(k:ℝ)) (reflected D x ++ carry k r v m) = doubleTrain D u v m := by
  rw [double_eq,h.2,carry,reflect_shift,reflected_append,reflected_twice,shift_append,shift_append,
    shift_append,shift_shift,Nat.cast_add,add_neg_cancel_right,List.append_assoc]

theorem move_both (D : WilsonData B C) (hr : r ∈ Future C)
    (k : ℕ) (u v : SeparatedWord C) (m : ℕ) :
    shift (↑(m+k) : ℝ) (reflected D (carry k r u m) ++ carry k r v m) =
      tripleTrain D u (center D r hr) v (m+k) := by
  rw [triple_eq,carry,carry,reflected_append,reflect_shift]
  simp only [center,shift_append,shift_shift,neg_add_cancel,shift_zero,List.append_assoc,two_mul]

theorem mixed_first (h : SplitAt D k r v y) (s : Samples T p)
    (a : carry k r u m ∈ Future C) :
    kernel D T (carry k r u m) y = (ObservablePhases.read T none (doubleTrain D u v m)).re := by
  rw [kernel,← stationary_time D s (disjoint_halves D a h.1) ((m+k:ℕ):ℝ),move_first D h]

theorem mixed_second (h : SplitAt D k r u x) (s : Samples T p)
    (a : carry k r v m ∈ Future C) :
    kernel D T x (carry k r v m) = (ObservablePhases.read T none (doubleTrain D u v m)).re := by
  rw [kernel,← stationary_time D s (disjoint_halves D h.1 a) (-(k:ℝ)),move_second D h]

theorem mixed_both (D : WilsonData B C) (hr : r ∈ Future C) (s : Samples T p)
    (a : carry k r u m ∈ Future C) (b : carry k r v m ∈ Future C) :
    kernel D T (carry k r u m) (carry k r v m) =
      (ObservablePhases.read T none (tripleTrain D u (center D r hr) v (m+k))).re := by
  rw [kernel,← stationary_time D s (disjoint_halves D a b) ((m+k:ℕ):ℝ),move_both D hr]

end

section
open WilsonHankel

variable {u v : SeparatedWord C} {r : Raw C} {k : ℕ}

def angle (T : Hierarchy C) (u v : SeparatedWord C) := (crossRead T v u).re

def tripleRead (T : Hierarchy C) (a u v : SeparatedWord C) : ℂ :=
  ∫ χ, star (signature T χ u) * (signature T χ a * signature T χ v) ∂T.phaseMeasure

def angleWeight (T : Hierarchy C) (a u v : SeparatedWord C) : ℝ := (tripleRead T a u v).re

def changeSquare (T : Hierarchy C) (u v : SeparatedWord C) : ℝ :=
  ∫ χ, ‖signature T χ u - signature T χ v‖^2 ∂T.phaseMeasure

theorem angle_eq (h : T.Reconstructed) (u v : SeparatedWord C) :
    cross (angle T) u v u v = changeSquare T u v := by
  unfold changeSquare
  rw [← cross_difference h]
  simp only [cross,angle,Complex.sub_re]
  ring

theorem triple_integrable (h : T.Reconstructed) (a u v : SeparatedWord C) :
    Integrable (fun χ => star (signature T χ u) * (signature T χ a * signature T χ v))
      T.phaseMeasure := by
  have := h.normalized
  exact ((signature_continuous h u).star.mul
    ((signature_continuous h a).mul (signature_continuous h v))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem weighted_eq (h : T.Reconstructed) (a u v : SeparatedWord C) :
    cross (angleWeight T a) u v u v =
      ∫ χ, (signature T χ a).re * ‖signature T χ u - signature T χ v‖^2 ∂T.phaseMeasure := by
  let F := fun x χ => star (signature T χ x) * (signature T χ a * signature T χ u) -
    star (signature T χ x) * (signature T χ a * signature T χ v)
  have j := triple_integrable h a
  have i : Integrable (fun χ => F u χ - F v χ) T.phaseMeasure :=
    ((j u u).sub (j u v)).sub ((j v u).sub (j v v))
  have e : (∫ χ, F u χ - F v χ ∂T.phaseMeasure).re = cross (angleWeight T a) u v u v := by
    rw [integral_sub ((j u u).sub' (j u v)) ((j v u).sub' (j v v))]
    simp only [integral_sub (j u u) (j u v),integral_sub (j v u) (j v v),
      Complex.sub_re,cross,angleWeight,tripleRead]
  rw [← e,← RCLike.re_eq_complex_re,← integral_re i,RCLike.re_eq_complex_re]
  apply integral_congr_ae
  refine ae_of_all _ fun χ => ?_
  have q : F u χ - F v χ = (‖signature T χ u - signature T χ v‖^2 : ℝ) *
      signature T χ a := by
    dsimp only [F]
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def,star_sub]
    ring
  dsimp only
  rw [q,Complex.re_ofReal_mul,mul_comm]

theorem weighted_bound (h : T.Reconstructed) (a : SeparatedWord C) :
    ∃ A : ℝ, 0 < A ∧ ∀ u v, cross (angleWeight T a) u v u v ≤ A * changeSquare T u v := by
  have := h.normalized
  have c := Complex.continuous_re.comp (signature_continuous h a)
  obtain ⟨M,m⟩ := (isCompact_range c).bddAbove
  refine ⟨max M 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun u v => ?_⟩
  rw [weighted_eq h,changeSquare,← integral_const_mul]
  have d := ((signature_continuous h u).sub (signature_continuous h v)).norm.pow 2
  refine integral_mono ((c.mul d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) ?_
  intro χ
  exact mul_le_mul_of_nonneg_right
    (le_trans (m (mem_range_self χ)) (le_max_left _ _)) (sq_nonneg _)

end

section
open WilsonHankel

variable {u v : SeparatedWord C} {r : Raw C} {k : ℕ}

variable {x y : Raw C}

theorem limit_two (l : Law D T) (u v : SeparatedWord C) :
    Tendsto (fun m => (ObservablePhases.read T none (doubleTrain D u v m)).re) atTop
      (𝓝 (angle T u v)) := by
  have t : Tendsto (fun m => ObservablePhases.read T none (doubleTrain D u v m)) atTop
      (𝓝 (crossRead T v u)) := by
    simpa [doubleTrain,crossRead,Fin.prod_univ_two,mul_comm] using
      l.trains 2 ![u,v] ![true,false]
  exact (Complex.continuous_re.tendsto _).comp t

theorem limit_three (l : Law D T) (k : ℕ) (a u v : SeparatedWord C) :
    Tendsto (fun m => (ObservablePhases.read T none (tripleTrain D u a v (m+k))).re)
      atTop (𝓝 (angleWeight T a u v)) := by
  have t : Tendsto (fun m => ObservablePhases.read T none (tripleTrain D u a v m)) atTop
      (𝓝 (tripleRead T a u v)) := by
    simpa [tripleTrain,tripleRead,Fin.prod_univ_succ,mul_assoc] using
      l.trains 3 ![u,a,v] ![true,false,false]
  exact (Complex.continuous_re.tendsto _).comp (t.comp (tendsto_add_atTop_nat k))

theorem limit_first (s : Samples T p) (l : Law D T) (hr : r ∈ Future C)
    (a : SplitAt D k r v y) (u : SeparatedWord C) :
    Tendsto (fun m => kernel D T (carry k r u m) y) atTop (𝓝 (angle T u v)) := by
  apply (limit_two l u v).congr'
  filter_upwards [carry_future k hr u] with m t
  exact (mixed_first a s t).symm

theorem limit_second (s : Samples T p) (l : Law D T) (hr : r ∈ Future C)
    (a : SplitAt D k r u x) (v : SeparatedWord C) :
    Tendsto (fun m => kernel D T x (carry k r v m)) atTop (𝓝 (angle T u v)) := by
  apply (limit_two l u v).congr'
  filter_upwards [carry_future k hr v] with m t
  exact (mixed_second a s t).symm

theorem limit_both (s : Samples T p) (l : Law D T) (hr : r ∈ Future C)
    (k : ℕ) (u v : SeparatedWord C) :
    Tendsto (fun m => kernel D T (carry k r u m) (carry k r v m)) atTop
      (𝓝 (angleWeight T (center D r hr) u v)) := by
  apply (limit_three l k (center D r hr) u v).congr'
  filter_upwards [carry_future k hr u,carry_future k hr v] with m a b
  exact (mixed_both D hr s a b).symm

end

section
open WilsonHankel

variable {u v : SeparatedWord C} {r : Raw C} {k : ℕ}

/-- For a fixed negative-time factor, an inequality for the mean
square change of two phase readings. The constant only depends on
the negative-time factor. The Hilbert space on the right is the
unselected reflection form from the Wilson integrals. -/
theorem phase_control (h : T.Reconstructed) (s : Samples T p) (l : Law D T)
    (b : PositiveOn (kernel D T) (Future C)) (k : ℕ) (hr : r ∈ Future C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (u v : SeparatedWord C) (x y : Raw C),
      SplitAt D k r u x → SplitAt D k r v y →
      changeSquare T u v ≤ A * cross (kernel D T) x y x y := by
  obtain ⟨A,hA,m⟩ := weighted_bound h (center D r hr)
  refine ⟨A,hA,?_⟩
  intro u v x y e f
  have a := limit_both s l hr k
  have j :
      Tendsto (fun n => cross (kernel D T) (carry k r u n) (carry k r v n)
          (carry k r u n) (carry k r v n)) atTop
        (𝓝 (cross (angleWeight T (center D r hr)) u v u v)) :=
    ((a u u).sub (a u v)).sub ((a v u).sub (a v v))
  have d : Tendsto (fun n => cross (kernel D T) (carry k r u n) (carry k r v n) x y)
      atTop (𝓝 (changeSquare T u v)) := by
    rw [← angle_eq h]
    exact ((limit_first s l hr e u).sub (limit_first s l hr f u)).sub
      ((limit_first s l hr e v).sub (limit_first s l hr f v))
  have t : Tendsto (fun n => cross (kernel D T) x y (carry k r u n) (carry k r v n))
      atTop (𝓝 (changeSquare T u v)) := by
    rw [← angle_eq h]
    exact ((limit_second s l hr e u).sub (limit_second s l hr e v)).sub
      ((limit_second s l hr f u).sub (limit_second s l hr f v))
  refine quadratic_limit hA j d t (m u v) ?_
  filter_upwards [carry_future k hr u,carry_future k hr v] with n i q
  exact b.combinations _ i _ q _ e.1 _ f.1 A

end

section
open WilsonHankel

/-- The early cluster can be placed strictly before one integer
plane. Both the empty and nonempty cases use the same finite argument. -/
theorem early_plane (D : WilsonData B C) {u : Raw C} (h : Good u) :
    ∃ k : ℕ, reflected D (shift (-(k:ℝ)) u) ∈ Future C := by
  have b : ∀ᶠ k : ℕ in atTop, ∀ x ∈ (u.map Prod.fst).toFinset, time x < k := by
    apply (eventually_all_finset _).mpr
    intro x _
    exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨k,hk⟩ := b.exists
  refine ⟨k,Good.reflected (Good.move h _) D,?_⟩
  intro x hx
  rw [reflected_points] at hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  rw [List.mem_reverse,shifted_points] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [flip_time,shift_time]
  linarith [hk b (List.mem_toFinset.mpr hb)]

theorem late_plane (k : ℕ) {v : Raw C} (h : Good v) {τ : ℝ} (ht : 0 < τ) :
    ∃ N : ℕ, shift (τ*N-k) v ∈ Future C := by
  have b : ∀ᶠ N : ℕ in atTop, ∀ x ∈ (v.map Prod.fst).toFinset, ((k:ℝ) - time x)/τ < N := by
    apply (eventually_all_finset _).mpr
    intro x _
    exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N,hN⟩ := b.exists
  refine ⟨N,Good.move h _,?_⟩
  intro x hx
  rw [shifted_points] at hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  rw [shift_time]
  linarith [(div_lt_iff₀ ht).mp (hN b (List.mem_toFinset.mpr hb))]

theorem split_moving (D : WilsonData B C) {A B' : Raw C} {k N : ℕ} {τ : ℝ} (ht : 0 < τ)
    (h : shift (τ*N-k) B' ∈ Future C) {t : ℝ} (e : (N:ℝ) ≤ t)
    {u : SeparatedWord C} (hu : u.val = A ++ shift (τ*t) B') :
    SplitAt D k (reflected D (shift (-(k:ℝ)) A)) u
      (shift (τ*(t-N)) (shift (τ*N-k) B')) := by
  refine ⟨shift_future h (mul_nonneg ht.le (sub_nonneg.mpr e)),?_⟩
  rw [hu,reflected_twice,shift_append,shift_shift,neg_add_cancel,shift_zero,
    shift_shift,shift_shift,show τ*N-k+(τ*(t-N)+k) = τ*t by ring]

end

section
open WilsonHankel

/-- Splitting a fixed configuration at its evaluation index realizes
the simultaneous shift used in the spectral test. -/
theorem split_sites (k : ℕ) (v : Fin n → C.Token) (x : Points n)
    (hx : StrictMono fun i => time (x i)) (t : ℝ) (ht : 0 ≤ t) :
    let w := (pack C v x (strict_separated hx)).val
    (atShift C k v x hx t ht).val = w.take k ++ shift t (w.drop k) := by
  let w := (pack C v x (strict_separated hx)).val
  change (atShift C k v x hx t ht).val = w.take k ++ shift t (w.drop k)
  have l : w.length = n := List.length_ofFn
  have m : (w.take k).length = min k n := by rw [List.length_take,l]
  apply List.ext_getElem
  · simp only [atShift,pack,shift,move,List.length_ofFn,List.length_append,List.length_map,
      List.length_drop,l,m]
    omega
  intro j h _
  have a : j < n := by simpa [atShift,pack] using h
  have b : ∀ i : Fin n, (x + t • velocities (stepTime k) : Points n) i =
      x i + WilsonTime.along (t * stepTime k i) := fun i => by
    change x i + t • WilsonTime.along (stepTime k i) = _
    rw [along_scale]
  by_cases e : j < k
  · rw [List.getElem_append_left (by rw [m]; omega),List.getElem_take]
    simp only [atShift,w,pack,List.getElem_ofFn,b,stepTime,ite_eq_left e,mul_zero]
    simp [WilsonTime.along]
  · rw [List.getElem_append_right (by rw [m]; omega)]
    have q : k + (j - (w.take k).length) = j := by omega
    simp only [shift,move,List.getElem_map,List.getElem_drop]
    simp only [w,pack] at q ⊢
    simp only [atShift,pack,List.getElem_ofFn,b,stepTime,ite_eq_right e,mul_one]
    have t' (h : k + (j - ((List.ofFn fun i => (x i,v i)).take k).length) < n) :
        (⟨_,h⟩ : Fin n) = ⟨j,a⟩ := Fin.ext q
    simp only [t']

theorem original_good {w : Raw C} (h : Good w) (k : ℕ) :
    Good (w.take k) ∧ Good (w.drop k) := by
  have a : Good (w.take k ++ w.drop k) := by rw [List.take_append_drop]; exact h
  rw [Good,List.map_append,List.nodup_append'] at a
  exact ⟨a.1,a.2.1⟩

end

section
open WilsonHankel

open WilsonDyadic

/-- A bounded finite prefix can always be absorbed in the prefactor.
This works even when no estimates for the early shifts are available. -/
theorem finite_prefix (F : ℕ → ℕ → ℝ) (D : ℝ) (N : ℕ)
    (h : ∀ i j, N ≤ i → j ≤ 2^i → F i j ≤ D * (1/16:ℝ)^(i-N)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i j : ℕ, j ≤ 2^i → F i j ≤ A * (1/16:ℝ)^i := by
  let P := fun i j => |F i j / (1/16:ℝ)^i|
  let s := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (2^i+1), P i j
  refine ⟨s + |D| * 16^N, by unfold s P; positivity, ?_⟩
  intro i j hj
  have ps : 0 ≤ s := by unfold s P; positivity
  by_cases e : N ≤ i
  · refine (h i j e hj).trans ?_
    have a : (1/16:ℝ)^(i-N) = 16^N * (1/16:ℝ)^i := by
      rw [one_div,inv_pow,inv_pow,pow_sub₀ _ (by norm_num) e,mul_inv_rev,inv_inv]
    rw [a,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        (le_add_of_nonneg_left ps)) (by positivity)
  · have b : P i j ≤ ∑ j ∈ Finset.range (2^i+1), P i j :=
      Finset.single_le_sum (f := P i) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    have u : (∑ j ∈ Finset.range (2^i+1), P i j) ≤ s :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (2^i+1), P i j)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_range.mpr (by omega))
    exact (div_le_iff₀ (by positivity)).mp
      ((le_abs_self _).trans (b.trans (u.trans (le_add_of_nonneg_right (by positivity)))))

end

section
open WilsonHankel

open WilsonDyadic

/-- Oscillations along an arbitrary uniform grid, with a common
physical time step. -/
def GridBound (D : WilsonData B C) (T : Hierarchy C) (τ : ℝ) : Prop :=
  ∀ w ∈ Future C, ∃ A : ℝ, ∀ i j m : ℕ, 0 < m → j ≤ m →
    stride (kernel D T) (fun t => shift t w) (τ*i) (j*(τ/m)) ≤ A * (1/16:ℝ)^i

def SparseBound (D : WilsonData B C) (T : Hierarchy C) (τ : ℝ) : Prop :=
  ∀ w ∈ Future C, sparse (kernel D T) (fun t => shift t w) τ

theorem sparse_grid (s : Samples T p)
    (b : PositiveOn (kernel D T) (Future C)) {τ : ℝ} (ht : 0 < τ)
    (h : SparseBound D T τ) : GridBound D T τ := by
  intro w hw
  exact ⟨_,Path.sparse_bound (path D s hw) b ht.le (h w hw)⟩

theorem step_grid (h : T.Reconstructed) (s : Samples T p) (l : Law D T)
    (b : PositiveOn (kernel D T) (Future C)) {τ : ℝ} (ht : 0 < τ)
    (d : LateDrop D T τ) : GridBound D T (2*τ) := by
  intro w hw
  let Q := tracePair D T w
  refine ⟨4*(Q 0-Q τ),fun i j m hm hj => ?_⟩
  have a : (j:ℝ) ≤ m := by exact_mod_cast hj
  have u : (j:ℝ) * (2*τ/m) ≤ 2*τ := by
    simpa only [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] using
      mul_le_mul_of_nonneg_right a (show 0 ≤ 2*τ/m by positivity)
  apply Path.oscillation (path D s hw) b (trace_continuous D h hw) (trace_integer D l hw)
    ht.le (d _ hw)
  · push_cast; linarith
  · exact le_add_of_nonneg_right (by positivity)
  · push_cast; linarith

end

section
open WilsonHankel

open WilsonDyadic

variable {τ : ℝ}

theorem via_grid (h : T.Reconstructed) (s : Samples T p) (l : Law D T)
    (b : PositiveOn (kernel D T) (Future C)) (ht : 0 < τ) (d : GridBound D T τ)
    {L R : Raw C} (hL : Good L) (hR : Good R)
    (W : ∀ t : ℝ, 0 ≤ t → SeparatedWord C)
    (e : ∀ t ht, (W t ht).val = L ++ shift (τ*t) R) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ i j : ℕ, j ≤ 2^i →
      changeSquare T (W (grid i j) (grid_nonneg i j)) (W i (Nat.cast_nonneg i)) ≤
        D₀ * (1/16:ℝ)^i := by
  obtain ⟨k,hk⟩ := early_plane D hL
  obtain ⟨N,hN⟩ := late_plane k hR ht
  let w := shift (τ*N-k) R
  obtain ⟨M,hM⟩ := d _ hN
  obtain ⟨A,hA,c⟩ := phase_control h s l b k hk
  let U := fun t : ℝ => shift (τ*(t-N)) w
  have lft (t : ℝ) (a : 0 ≤ t) (z : (N:ℝ) ≤ t) :
      SplitAt D k (reflected D (shift (-(k:ℝ)) L)) (W t a) (U t) :=
    split_moving D ht hN z (e _ _)
  let F := fun i j : ℕ => changeSquare T (W (grid i j) (grid_nonneg i j))
    (W i (Nat.cast_nonneg i))
  apply finite_prefix F (A*M) N
  intro i j hi hj
  have a : (N:ℝ) ≤ i := by exact_mod_cast hi
  have r : (i:ℝ) ≤ grid i j := by unfold grid; exact le_add_of_nonneg_right (by positivity)
  have q := c _ _ _ _ (lft _ (grid_nonneg i j) (a.trans r)) (lft _ (Nat.cast_nonneg i) a)
  have o := hM (i-N) j (2^i) (by positivity) hj
  have eq : τ * (grid i j - N) = τ * ((i:ℝ)-N) + j*(τ/((2^i:ℕ):ℝ)) := by
    unfold grid; push_cast; ring
  rw [Nat.cast_sub hi,stride] at o
  dsimp only [U] at q
  rw [eq] at q
  rw [mul_assoc A]
  exact q.trans (mul_le_mul_of_nonneg_left o hA.le)

end

section
open WilsonHankel

open WilsonDyadic
theorem phase_from_grid (h : T.Reconstructed) (s : Samples T p) (l : Law D T)
    (b : PositiveOn (kernel D T) (Future C)) {τ : ℝ} (ht : 0 < τ) (d : GridBound D T τ) :
    PhaseSquare T (τ) := by
  intro n k _ v x hx
  choose w hw using fun i => h.represents (v i)
  have e : T.project ∘ w = v := funext hw
  let u := pack C w x (strict_separated hx)
  let W := fun (t : ℝ) (a : 0 ≤ t) =>
    atShift C k w x hx (τ*t) (mul_nonneg (by positivity) a)
  obtain ⟨gL,gR⟩ := original_good (show Good u.val from u.property) k
  obtain ⟨A,hA,H⟩ := via_grid h s l b ht d gL gR W
    (fun t a => split_sites k w x hx _ (mul_nonneg (by positivity) a))
  refine ⟨A,hA,fun i j hj => ?_⟩
  have z := H i j hj
  simp only [changeSquare,W,atShift,signature_pack,e] at z
  exact z

theorem phase_from_drop (h : T.Reconstructed) (s : Samples T p) (l : Law D T)
    (b : PositiveOn (kernel D T) (Future C)) {τ : ℝ} (ht : 0 < τ) (d : LateDrop D T τ) :
    PhaseSquare T (2*τ) :=
  phase_from_grid h s l b (by positivity) (step_grid h s l b ht d)

theorem gap_from_drop (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {τ : ℝ} (ht : 0 < τ)
    (d : LatticeDrop D p τ) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate (2*τ))) := by
  obtain ⟨P⟩ := h.vacuumSectors
  have s := samples r hp h
  have t := (drop_iff D (continuum_sampled r hp h) ht.le).mp d
  exact gap_of_phase_square h.reconstruction P (by positivity : 0 < 2*τ)
    (phase_from_drop h.reconstruction s h.phaseCorrelations (reflection_form D c hp s) ht t)

/-- A finite Wilson inequality sufficient for the gap. There are
just three positive-time separations for each test and index, in the
original physical units. -/
theorem november_drop (construction : NovemberExistence)
    (estimate : ∀ (g : GaugeGroup), g.IsSimple → ∀ {B : Maxwell.Reference g}
      {C : WilsonFamily g}, WilsonTrajectory B C → ∀ (D : WilsonData B C)
      (V : PeriodPointTable C) (p : ℕ → ℕ) (T : Hierarchy C), StrictMono p →
      FixedPointReturns C V → ContinuumLimit D V p T →
      ∃ τ, 0 < τ ∧ LatticeDrop D p τ) : NovemberTarget := by
  intro G
  obtain ⟨M,_⟩ := november_models construction G id strictMono_id
  obtain ⟨D,V,r,h⟩ := M.limit
  obtain ⟨τ,ht,d⟩ := estimate _ G.property M.realizes.1 D V M.indices M.hierarchy M.strict r h
  obtain ⟨z,p,e⟩ := M.spectrum_facts
  exact ⟨M,z,p,e,rate (2*τ),rate_pos (by positivity),gap_from_drop M.realizes.1 r M.strict h ht d⟩

end

end Reflected

end
end WilsonPublicCheck

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Reflected
open Wilson Wilson.ObservablePhases Mirror
open scoped Classical

variable {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonHankel

open WilsonDyadic

open WilsonResampling
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

/-- The only unintegrated variables are the spatial links at the
two reflection planes. -/
def varianceAt (D : WilsonData B C) (p : ℕ → ℕ) (u v : Raw C) (b : ℕ × ℕ) : ℝ := by
  let N := b.2
  let m := p b.1
  let l := C.period m * C.denominator N
  let R := observable D (symmetric C) N m
  have := C.probability
  exact wallVariance (productLaw l C.haar) (density (action g l (C.beta N m)))
    (density_pos _) (front l (half C N m)) (R u - R v)

theorem mirror_variance (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) {l : ℕ+} {K : ℕ} (h : l.val = 2*K) (f : C(Configuration g l,ℂ))
    (u : ∀ U V, EqOn U V (front l K ∪ walls l K) → f U = f V) :
    WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) f f =
      wallVariance (productLaw l ν) (density (action g l β)) (density_pos _) (front l K) f +
        ‖∫ U, f U ∂wilsonLaw g l β ν‖^2 := by
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right (productLaw l ν)
  rw [law_eq]
  exact wall_formula _ _ (density_pos _) (front_local h g β) (outside l K) (fixed_walls h)
    twice_links (tilt_invariant _ _ _ (reversal_prior ν l) (weight_reversed β)) f u
    (fun U V e => u _ _ (reversed_uses h e))

theorem variance_identity (D : WilsonData B C) (c : WilsonTrajectory B C)
    (p : ℕ → ℕ) (b : ℕ × ℕ) {u v : Raw C}
    (fu : FrontOnly C (symmetric C) b.2 (p b.1) u)
    (fv : FrontOnly C (symmetric C) b.2 (p b.1) v) :
    cross (kernelAt D p b) u v u v = varianceAt D p u v b +
      ‖integralAt C (symmetric C) p u b - integralAt C (symmetric C) p v b‖^2 := by
  let N := b.2
  let m := p b.1
  let l := C.period m * C.denominator N
  let R := observable D (symmetric C) N m
  let ν := wilsonLaw g l (C.beta N m) C.haar
  have := C.probability
  have := C.invariantHaar
  have : IsProbabilityMeasure ν := by
    unfold ν
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  have I (x : Raw C) : Integrable (R x) ν :=
    (R x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : ∀ U V, EqOn U V (front l (half C N m) ∪ walls l (half C N m)) →
      (R u - R v) U = (R u - R v) V := by
    intro U V e
    exact congrArg₂ (· - ·) (fu U V (e.mono subset_union_left)) (fv U V (e.mono subset_union_left))
  have a : WilsonPairing.reflect ν (reversal g l) (R u - R v) (R u - R v) =
      varianceAt D p u v b + ‖∫ x, (R u - R v) x ∂ν‖^2 :=
    mirror_variance C.haar _ (even_period c N m) _ h
  rw [WilsonPairing.sub_left,WilsonPairing.sub_right,WilsonPairing.sub_right] at a
  have e : (∫ x, (R u - R v) x ∂ν) = integralAt C (symmetric C) p u b -
      integralAt C (symmetric C) p v b := integral_sub (I u) (I v)
  rw [e] at a
  exact a

theorem variance_limit (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {w : Raw C} (a : w ∈ Future C) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Tendsto (varianceAt D p (shift (r+t) w) (shift r w)) latticeLimit
      (𝓝 (stride (kernel D T) (fun u => shift u w) r t)) := by
  let u := shift (r+t) w
  let v := shift r w
  have hu : u ∈ Future C := shift_future a (add_nonneg hr ht)
  have hv : v ∈ Future C := shift_future a hr
  have l (x y : Raw C) (e : x ∈ Future C) (f : y ∈ Future C) := kernel_limit D s e f
  have b : Tendsto (fun i => cross (kernelAt D p i) u v u v) latticeLimit
      (𝓝 (cross (kernel D T) u v u v)) :=
    ((l u u hu hu).sub (l u v hu hv)).sub ((l v u hv hu).sub (l v v hv hv))
  have j : Tendsto (fun i =>
      ‖integralAt C (symmetric C) p u i - integralAt C (symmetric C) p v i‖^2)
      latticeLimit (𝓝 0) := by
    have z := ((s _ (symmetric_approx C) u hu.1).sub
      (s _ (symmetric_approx C) v hv.1)).norm.pow 2
    have eq : ObservablePhases.read T none u = ObservablePhases.read T none v :=
      (stationary_time D s a.1 _).trans (stationary_time D s a.1 _).symm
    rw [eq,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at z
    exact z
  have z := b.sub j
  rw [sub_zero] at z
  apply z.congr'
  filter_upwards [front_eventually D c (symmetric_approx C) hp hu,
    front_eventually D c (symmetric_approx C) hp hv] with i x y
  exact sub_eq_of_eq_add (variance_identity D c p i x y)

def WallBound (D : WilsonData B C) (p : ℕ → ℕ) (τ : ℝ) : Prop :=
  ∀ w ∈ Future C, ∃ A : ℝ, ∃ᶠ i : ℕ in atTop, ∃ᶠ b in latticeLimit,
    varianceAt D p (shift (τ*i+τ) w) (shift (τ*i) w) b ≤ A * (1/16:ℝ)^i

theorem wall_sparse (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {τ : ℝ} (ht : 0 < τ) (d : WallBound D p τ) :
    SparseBound D T τ := by
  intro w hw
  obtain ⟨A,a⟩ := d w hw
  refine ⟨A,a.mono ?_⟩
  intro i hi
  exact le_of_tendsto_of_frequently (variance_limit D c hp s hw ht.le
    (mul_nonneg ht.le (Nat.cast_nonneg i))) hi

theorem gap_from_walls (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {τ : ℝ} (ht : 0 < τ)
    (d : WallBound D p τ) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate τ)) := by
  obtain ⟨P⟩ := h.vacuumSectors
  have s := samples r hp h
  have b := reflection_form D c hp s
  have q := sparse_grid s b ht (wall_sparse D c hp s ht d)
  exact gap_of_phase_square h.reconstruction P ht
    (phase_from_grid h.reconstruction s h.phaseCorrelations b ht q)

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.phase_control
#print axioms WilsonPublicCheck.Reflected.sparse_grid
#print axioms WilsonPublicCheck.Reflected.phase_from_grid
#print axioms WilsonPublicCheck.Reflected.gap_from_drop
#print axioms WilsonPublicCheck.Reflected.november_drop
#print axioms WilsonPublicCheck.Reflected.variance_identity
#print axioms WilsonPublicCheck.Reflected.variance_limit
#print axioms WilsonPublicCheck.Reflected.gap_from_walls
