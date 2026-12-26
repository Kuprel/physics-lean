import CheckMirror
import CheckCopies

/-!
# Positive-time products in the actual Wilson limit

Sampling with odd rounding preserves time reflection. Arbitrary
translated samplings and the public fixed-period limit imply
translation invariance after both limits. A fixed stencil eventually
stays in the correct half of the torus. Reflection positivity then
passes to point products, with all terms taken on one cutoff family.

The reflected two-point function along a translation orbit depends
only on the sum of the shifts. No spectral or exponential estimate
is used.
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

/-- A sampling rule on the covering lattice. Integer coordinates
are reduced modulo the physical period only after sampling. -/
abbrev Nodes := ℕ → Spacetime → Axis → ℤ

def Approx (C : WilsonFamily g) (f : Nodes) : Prop :=
  ∀ x i, Tendsto (fun N => C.mesh N * (f N x i : ℝ)) atTop (𝓝 (x i))

def node (C : WilsonFamily g) (f : Nodes) (N m : ℕ) (x : Spacetime) :
    Site (C.period m * C.denominator N) := fun i => f N x i

def flip (x : Spacetime) : Spacetime :=
  WithLp.toLp 2 fun i => if i = timeAxis then -x i else x i

theorem flip_time (x : Spacetime) : time (flip x) = - time x := by
  simp [time,flip]

theorem flip_twice (x : Spacetime) : flip (flip x) = x := by
  ext i
  by_cases e : i = timeAxis <;> simp [flip,e]

/-- Rounding toward the same half-integer tie on both sides of
a mirror would break exact reflection. Use odd rounding. -/
def symmetric (C : WilsonFamily g) : Nodes :=
  fun N x i => if x i < 0 then -round (((C.denominator N).val : ℝ) * (-x i))
    else round (((C.denominator N).val : ℝ) * x i)

theorem symmetric_approx (C : WilsonFamily g) : Approx C (symmetric C) := by
  intro x i
  by_cases h : x i < 0
  · simp only [symmetric,ite_eq_left h,Int.cast_neg,mul_neg]
    simpa only [neg_neg,snapped,mul_neg] using (snapped_limit C (-x i)).neg
  · simp only [symmetric,ite_eq_right h]
    exact snapped_limit C (x i)

theorem symmetric_flip (C : WilsonFamily g) (N m : ℕ) (x : Spacetime) :
    node C (symmetric C) N m (flip x) = timeMirror (node C (symmetric C) N m x) := by
  funext i
  by_cases e : i = timeAxis
  · subst i
    have k : flip x timeAxis = -(x timeAxis) := flip_time x
    have eq : symmetric C N (flip x) timeAxis = -symmetric C N x timeAxis := by
      rcases lt_trichotomy (x timeAxis) 0 with a|a|a
      · simp [symmetric,k,a,not_lt.mpr (neg_nonneg.mpr a.le)]
      · simp [symmetric,k,a]
      · simp [symmetric,k,not_lt.mpr a.le,a]
    simp only [node,timeMirror,ite_true,eq,Int.cast_neg]
  · have k : flip x i = x i := ite_eq_right e
    simp only [node,symmetric,timeMirror,k,ite_eq_right e]

def moved (b : Spacetime) (f : Nodes) : Nodes :=
  fun N x i => f N (x-b) i + f N b i

theorem Approx.moved {f : Nodes} (h : Approx C f) (b : Spacetime) :
    Approx C (Reflected.moved b f) := by
  intro x i
  simp only [Reflected.moved,Int.cast_add,mul_add]
  simpa only [PiLp.sub_apply,sub_add_cancel] using (h (x-b) i).add (h b i)

theorem node_moved (C : WilsonFamily g) (f : Nodes) (N m : ℕ) (x b : Spacetime) :
    node C (moved b f) N m (x+b) = node C f N m x + node C f N m b := by
  funext i
  simp only [node,moved,Pi.add_apply,add_sub_cancel_right,Int.cast_add]

section
variable {f : Nodes}

theorem coordinate (m : ℕ) {a : ℕ → ℤ} {z : ℝ}
    (h : Tendsto (fun N => C.mesh N * (a N : ℝ)) atTop (𝓝 z))
    (i : z ∈ Ioo (-((C.period m).val / (2:ℝ))) ((C.period m).val / (2:ℝ))) :
    Tendsto (fun N => C.mesh N *
        ((ZMod.valMinAbs ((a N : ℤ) : ZMod (C.period m * C.denominator N).val)) : ℝ))
      atTop (𝓝 z) := by
  apply h.congr'
  filter_upwards [h.eventually (isOpen_Ioo.mem_nhds i)] with N hn
  let d := (C.denominator N).val
  let r := (C.period m).val
  have dp : (0:ℝ) < d := by exact_mod_cast (C.denominator N).pos
  change -(r/2 : ℝ) < (d : ℝ)⁻¹ * a N ∧ (d : ℝ)⁻¹ * a N < (r/2 : ℝ) at hn
  have l := (lt_inv_mul_iff₀ dp).mp hn.1
  have u := (inv_mul_lt_iff₀ dp).mp hn.2
  have e : ZMod.valMinAbs ((a N : ℤ) : ZMod (C.period m * C.denominator N).val) = a N := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl,?_⟩
    rw [PNat.mul_coe]
    change (a N * 2 : ℤ) ∈ Ioc (-(↑(r*d) : ℤ)) (↑(r*d) : ℤ)
    constructor
    · exact_mod_cast (show -((r:ℝ)*d) < (a N:ℝ)*2 by linarith)
    · exact_mod_cast (show (a N:ℝ)*2 ≤ (r:ℝ)*d by linarith)
  rw [e]

theorem Approx.positions (h : Approx C f) (m : ℕ) (x : Points n)
    (u : interiorPeriod C m x) :
    Tendsto (fun N => nodePosition C N m (fun i => node C f N m (x i))) atTop (𝓝 x) := by
  have a (i : Fin n) :
      Tendsto (fun N => (C.place N m (node C f N m (x i))).ofLp) atTop (𝓝 (x i).ofLp) :=
    tendsto_pi_nhds.mpr fun j => coordinate (C := C) m (a := fun N => f N (x i) j)
      (h (x i) j) (u i j)
  have b : Tendsto (fun N => (nodePosition C N m (fun i => node C f N m (x i))).ofLp)
      atTop (𝓝 x.ofLp) :=
    tendsto_pi_nhds.mpr fun i =>
      ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).tendsto (x i).ofLp).comp (a i)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => Spacetime)).tendsto x.ofLp).comp b

end

/-- A word evaluated in the actual finite-volume fields. -/
def value (C : WilsonFamily g) (f : Nodes) (N m : ℕ) (w : ObservablePhases.Word C)
    (U : Configuration g (C.period m * C.denominator N)) : ℂ :=
  (w.map fun z => C.insertion N m z.2 (node C f N m z.1) U).prod

def observable (D : WilsonData B C) (f : Nodes) (N m : ℕ) (w : ObservablePhases.Word C) :
    C(Configuration g (C.period m * C.denominator N),ℂ) :=
  ⟨value C f N m w,by
    induction w with
    | nil => exact continuous_const
    | cons z w ih => exact (D.regular.continuous _ _ _ _).mul ih⟩

theorem value_eq (C : WilsonFamily g) (f : Nodes) (N m : ℕ) (w : ObservablePhases.Word C)
    (U : Configuration g (C.period m * C.denominator N)) :
    value C f N m w U =
      ∏ i : Fin w.length, C.insertion N m (w.get i).2 (node C f N m (w.get i).1) U := by
  let v := fun z : Spacetime × C.Token => C.insertion N m z.2 (node C f N m z.1) U
  have r : List.ofFn (fun i => v (w.get i)) = w.map v := by
    change List.ofFn (v ∘ w.get) = w.map v
    rw [← List.map_ofFn,List.ofFn_get]
  change (w.map v).prod = ∏ i, v (w.get i)
  rw [← r, List.prod_ofFn]

theorem value_append (C : WilsonFamily g) (f : Nodes) (N m : ℕ) (u w : ObservablePhases.Word C)
    (U : Configuration g (C.period m * C.denominator N)) :
    value C f N m (u++w) U = value C f N m u U * value C f N m w U := by
  rw [value,List.map_append,List.prod_append]
  rfl

def integralAt (C : WilsonFamily g) (f : Nodes) (p : ℕ → ℕ) (w : ObservablePhases.Word C)
    (a : ℕ × ℕ) : ℂ :=
  ∫ U, value C f a.2 (p a.1) w U
    ∂wilsonLaw g (C.period (p a.1) * C.denominator a.2) (C.beta a.2 (p a.1)) C.haar

def Samples (T : Hierarchy C) (p : ℕ → ℕ) : Prop :=
  ∀ f, Approx C f → ∀ w : ObservablePhases.Word C, (w.map Prod.fst).Nodup →
    Tendsto (integralAt C f p w) latticeLimit (𝓝 (ObservablePhases.read T none w))

theorem samples (r : FixedPointReturns C V) (hp : StrictMono p)
    (h : ContinuumLimit D V p T) : Samples T p := by
  intro f a w z
  let x := listPoints w
  let v : Fin w.length → C.Token := fun i => (w.get i).2
  have hx := separated_list z
  have l : Tendsto (fun k => periodValue V (p k) v x) atTop
      (𝓝 (ObservablePhases.read T none w)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.pointwise _ v {x} isCompact_singleton (singleton_subset_iff.mpr hx) ε hε]
      with k q
    exact q x (mem_singleton _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [hp.tendsto_atTop.eventually (eventually_interior C x),
    Metric.tendsto_nhds.mp l _ (half_pos hε)] with k b lim
  obtain ⟨δ,hd,e⟩ := r.fixedPeriod (p k) _ v {x} isCompact_singleton
    (singleton_subset_iff.mpr ⟨hx,b⟩) _ (half_pos hε)
  filter_upwards [e, Metric.tendsto_nhds.mp (Approx.positions a (p k) x b) δ hd] with N s t
  have u := s x (mem_singleton x) _ t
  simp only [integralAt,value_eq]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add u lim).trans_eq (add_halves _))

def move (b : Spacetime) (w : ObservablePhases.Word C) : ObservablePhases.Word C :=
  w.map fun z => (z.1+b,z.2)

theorem value_move (D : WilsonData B C) (f : Nodes) (N m : ℕ) (b : Spacetime)
    (w : ObservablePhases.Word C) (U : Configuration g (C.period m * C.denominator N)) :
    value C (moved b f) N m (move b w) U =
      value C f N m w (shifted g (node C f N m b) U) := by
  simp only [move,value,List.map_map,Function.comp_def,node_moved,D.translate]
  rfl

theorem integral_move (D : WilsonData B C) (f : Nodes) (p : ℕ → ℕ) (b : Spacetime)
    (w : ObservablePhases.Word C) (a : ℕ × ℕ) :
    integralAt C (moved b f) p (move b w) a = integralAt C f p w a := by
  rcases a with ⟨k,N⟩
  have := C.probability
  have := C.invariantHaar
  have := countable g
  have m := shift_law C.haar (node C f N (p k) b) (C.beta N (p k))
  have z := integral_map (μ := wilsonLaw g (C.period (p k) * C.denominator N) (C.beta N (p k)) C.haar)
    m.measurable.aemeasurable
    (observable D f N (p k) w).continuous.aestronglyMeasurable
  rw [m.map_eq] at z
  simp only [integralAt,value_move D]
  exact z.symm

abbrev Raw (C : WilsonFamily g) := ObservablePhases.Word C
def Good (w : Raw C) := (w.map Prod.fst).Nodup

theorem Good.move {w : Raw C} (h : Good w) (b : Spacetime) : Good (Reflected.move b w) := by
  have z : Function.Injective (fun x : Spacetime => x+b) :=
    fun _ _ e => add_right_cancel e
  have j := List.Nodup.map z h
  simpa only [Good,Reflected.move,List.map_map,Function.comp_def] using j

/-- All Euclidean translations act on the unselected moments. This
consumes the lattice translation rule and the two limits in their
specified order. -/
theorem stationary (D : WilsonData B C) (s : Samples T p) (w : Raw C) (h : Good w)
    (b : Spacetime) :
    ObservablePhases.read T none (move b w) = ObservablePhases.read T none w := by
  apply tendsto_nhds_unique (s _ (Approx.moved (symmetric_approx C) b) _ (Good.move h b))
  exact (s _ (symmetric_approx C) w h).congr' (Eventually.of_forall fun a =>
    (integral_move D _ p b w a).symm)

theorem reflected_points (D : WilsonData B C) (w : Raw C) :
    (reflected D w).map Prod.fst = (w.map Prod.fst).reverse.map flip := by
  simp [reflected,flip,List.map_map,Function.comp_def]

theorem Good.reflected {w : Raw C} (h : Good w) (D : WilsonData B C) :
    Good (ObservablePhases.reflected D w) := by
  unfold Good
  rw [reflected_points]
  exact List.Nodup.map (Function.Involutive.injective flip_twice) (List.nodup_reverse.mpr h)

theorem reflected_twice (D : WilsonData B C) (w : Raw C) :
    reflected D (reflected D w) = w := by
  let r : Spacetime × C.Token → Spacetime × C.Token := fun e => (flip e.1,D.starToken e.2)
  have e : r ∘ r = id := funext fun x => Prod.ext (flip_twice _) (D.star_involutive _)
  change ((w.reverse.map r).reverse.map r) = _
  rw [← List.map_reverse,List.reverse_reverse,List.map_map,e,List.map_id]

theorem reflected_append (D : WilsonData B C) (u w : Raw C) :
    reflected D (u++w) = reflected D w ++ reflected D u := by
  simp only [reflected,List.reverse_append,List.map_append]

def Future (C : WilsonFamily g) : Set (Raw C) :=
  {w | Good w ∧ ∀ x ∈ w.map Prod.fst, 0 < time x}

theorem disjoint_halves (D : WilsonData B C) {u w : Raw C} (a : u ∈ Future C) (b : w ∈ Future C) :
    Good (reflected D u ++ w) := by
  rw [Good,List.map_append,List.nodup_append']
  refine ⟨Good.reflected a.1 D,b.1,?_⟩
  intro x hx hx'
  rw [reflected_points] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have p := b.2 _ hx'
  rw [flip_time] at p
  exact (not_lt_of_ge (neg_nonpos.mpr (a.2 y (List.mem_reverse.mp hy)).le)) p

section
/-- Time reflection, conjugation and reversal of the product are all
taken at the very same spacing. The assertion is uniform in the period. -/
theorem value_reflected (D : WilsonData B C) (w : Raw C) :
    ∀ᶠ N in atTop, ∀ m U,
      value C (symmetric C) N m (reflected D w) U =
        star (value C (symmetric C) N m w (timeMirrorLinks U)) := by
  induction w with
  | nil =>
    filter_upwards with N m U
    simp [reflected,value]
  | cons z w ih =>
    filter_upwards [ih,D.reflection z.2] with N t a m U
    rw [show reflected D (z::w) = reflected D w ++ [(flip z.1,D.starToken z.2)] by
      simp [reflected,flip],value_append,t]
    change _ * (C.insertion N m (D.starToken z.2) (node C (symmetric C) N m (flip z.1)) U * 1) =
      star (C.insertion N m z.2 (node C (symmetric C) N m z.1) (timeMirrorLinks U) *
        value C (symmetric C) N m w (timeMirrorLinks U))
    rw [symmetric_flip,a,mul_one,star_mul]

def half (C : WilsonFamily g) (N m : ℕ) := (C.period m * C.denominator N).val / 2

theorem even_period (c : WilsonTrajectory B C) (N m : ℕ) :
    (C.period m * C.denominator N).val = 2 * half C N m := by
  unfold half
  rw [PNat.mul_coe]
  have e : 2 ∣ (C.period m).val * (C.denominator N).val :=
    dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 4) (c.periodFour m)) _
  exact (Nat.mul_div_cancel' e).symm

variable {f : Nodes}

theorem stencil_inside (c : WilsonTrajectory B C) (a : Approx C f) (x : Spacetime)
    (R : ℕ) (hx : (R:ℝ) < time x) (m : ℕ)
    (h : time x < (C.period m).val / (2:ℝ) - R) (z : Axis → ℤ) :
    ∀ᶠ N in atTop, R * (C.denominator N).val < height ((fun i => (z i : ZMod (C.period m * C.denominator N).val)) +
      node C f N m x) ∧ height ((fun i => (z i : ZMod (C.period m * C.denominator N).val)) +
      node C f N m x) + R * (C.denominator N).val < (C.period m * C.denominator N).val / 2 := by
  let b := fun N => z timeAxis + f N x timeAxis
  have lim : Tendsto (fun N => C.mesh N * (b N : ℝ)) atTop (𝓝 (time x)) := by
    simpa only [b,time,Int.cast_add,mul_add,zero_mul,zero_add]
      using ((mesh_limit C).mul_const (z timeAxis : ℝ)).add (a x timeAxis)
  filter_upwards [lim.eventually (isOpen_Ioo.mem_nhds
    (show time x ∈ Ioo (R:ℝ) ((C.period m).val / (2:ℝ) - R) from ⟨hx,h⟩))] with N e
  let d := (C.denominator N).val
  let r := (C.period m).val
  have dp : (0:ℝ) < d := by exact_mod_cast (C.denominator N).pos
  change (R:ℝ) < (d : ℝ)⁻¹ * b N ∧ (d : ℝ)⁻¹ * b N < r/2-R at e
  have y := (lt_inv_mul_iff₀ dp).mp e.1
  have j := (inv_mul_lt_iff₀ dp).mp e.2
  have l : (↑(R*d) : ℤ) < b N := by
    exact_mod_cast (show (R:ℝ)*d < b N by linarith)
  have u : (b N + (↑(R*d) : ℤ)) * 2 < (↑(C.period m * C.denominator N).val : ℤ) := by
    rw [PNat.mul_coe]
    exact_mod_cast (show ((b N:ℝ) + (R:ℝ)*d)*2 < (r:ℝ)*d by linarith)
  let i := ((fun i => (z i : ZMod (C.period m * C.denominator N).val)) + node C f N m x) timeAxis
  have w : ZMod.valMinAbs i = b N := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨?_,by constructor <;> omega⟩
    simp only [i,b,Pi.add_apply,node,Int.cast_add]
  have k := (ZMod.valMinAbs_nonneg_iff i).mp (by omega)
  rw [ZMod.valMinAbs_def_pos,ite_eq_left k] at w
  have ev := even_period c N m
  unfold half at ev
  change R*d < i.val ∧ i.val + R*d < _
  omega

end

def strip (l : ℕ+) (K n : ℕ) : Set (Link l) :=
  {e | n < height e.1 ∧ height e.1 + n < K}

def StripOnly (C : WilsonFamily g) (f : Nodes) (R N m : ℕ) (w : Raw C) : Prop :=
  ∀ U V, EqOn U V (strip (C.period m * C.denominator N) (half C N m)
    (R * (C.denominator N).val)) → value C f N m w U = value C f N m w V

theorem single_strip (D : WilsonData B C) (c : WilsonTrajectory B C) {f : Nodes}
    (a : Approx C f) (x : Spacetime) (R : ℕ) (hx : (R:ℝ) < time x) (v : C.Token) (m : ℕ)
    (h : time x < (C.period m).val / (2:ℝ) - R) :
    ∀ᶠ N in atTop, StripOnly C f R N m [(x,v)] := by
  obtain ⟨S,k⟩ := D.regular.localSupport v
  have e := (eventually_all_finset S).mpr fun z _ => stencil_inside c a x R hx m h z
  filter_upwards [e] with N t
  intro U V w
  simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply k
  intro j hj _
  obtain ⟨z,hz,l⟩ := Finset.mem_image.mp hj
  have y := t z hz
  rw [l] at y
  exact w (show j ∈ strip _ _ _ from y)

theorem strip_fixed (D : WilsonData B C) (c : WilsonTrajectory B C) {f : Nodes}
    (a : Approx C f) (m : ℕ) {w : Raw C} (R : ℕ)
    (hw : ∀ x ∈ w.map Prod.fst, (R:ℝ) < time x)
    (hk : ∀ z ∈ w.toFinset, time z.1 < (C.period m).val / (2:ℝ) - R) :
    ∀ᶠ N in atTop, StripOnly C f R N m w := by
  have d : ∀ᶠ N in atTop, ∀ z ∈ w.toFinset, StripOnly C f R N m [z] := by
    apply (eventually_all_finset w.toFinset).mpr
    intro z hz
    exact single_strip D c a z.1 R (hw _ (List.mem_map_of_mem (List.mem_toFinset.mp hz))) z.2 _
      (hk z hz)
  filter_upwards [d] with N h
  intro U V e
  unfold value
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  have b := h z (List.mem_toFinset.mpr hz) U V e
  simpa only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using b

theorem strip_eventually (D : WilsonData B C) (c : WilsonTrajectory B C) {f : Nodes}
    (a : Approx C f) (hp : StrictMono p) {w : Raw C} (R : ℕ)
    (hw : ∀ x ∈ w.map Prod.fst, (R:ℝ) < time x) :
    ∀ᶠ b in latticeLimit, StripOnly C f R b.2 (p b.1) w := by
  apply eventually_curry_iff.mpr
  have r : Tendsto (fun k => ((C.period (p k)).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop)
  have j : ∀ᶠ k in atTop, ∀ z ∈ w.toFinset, time z.1 < (C.period (p k)).val / (2:ℝ) - R := by
    apply (eventually_all_finset w.toFinset).mpr
    intro z _
    filter_upwards [r.eventually (eventually_gt_atTop (2*(time z.1+R)))] with k h
    linarith
  filter_upwards [j] with k hk
  exact strip_fixed D c a (p k) R hw hk

def FrontOnly (C : WilsonFamily g) (f : Nodes) (N m : ℕ) (w : Raw C) : Prop :=
  ∀ U V, EqOn U V (front (C.period m * C.denominator N) (half C N m)) →
    value C f N m w U = value C f N m w V

theorem strip_front {K n : ℕ} {l : ℕ+} : strip l K n ⊆ front l K := by
  rintro e ⟨i,h⟩
  exact ⟨by omega,Or.inl (by omega)⟩

theorem front_eventually (D : WilsonData B C) (c : WilsonTrajectory B C) {f : Nodes}
    (a : Approx C f) (hp : StrictMono p) {w : Raw C} (hw : w ∈ Future C) :
    ∀ᶠ b in latticeLimit, FrontOnly C f b.2 (p b.1) w := by
  have z : ∀ x ∈ w.map Prod.fst, ((0:ℕ):ℝ) < time x := by simpa using hw.2
  filter_upwards [strip_eventually D c a hp 0 z] with i h
  exact fun U V e => h U V (e.mono strip_front)

section
open WilsonHankel

/-- Real part of the reflected two-word reading. -/
def kernel (D : WilsonData B C) (T : Hierarchy C) (u w : Raw C) : ℝ :=
  (ObservablePhases.read T none (reflected D u ++ w)).re

def kernelAt (D : WilsonData B C) (p : ℕ → ℕ) (b : ℕ × ℕ) (u w : Raw C) : ℝ :=
  let N := b.2
  let m := p b.1
  let l := C.period m * C.denominator N
  let R := observable D (symmetric C) N m
  WilsonPairing.reflect (wilsonLaw g l (C.beta N m) C.haar) (reversal g l) (R u) (R w)

theorem kernel_limit (D : WilsonData B C) (s : Samples T p) {u w : Raw C}
    (a : u ∈ Future C) (b : w ∈ Future C) :
    Tendsto (fun i => kernelAt D p i u w) latticeLimit (𝓝 (kernel D T u w)) := by
  have h := s _ (symmetric_approx C) _ (disjoint_halves D a b)
  apply ((Complex.continuous_re.tendsto _).comp h).congr'
  apply eventually_curry_iff.mpr
  filter_upwards with k
  filter_upwards [value_reflected D u] with N e
  simp only [Function.comp_apply,integralAt,value_append,e,kernelAt,WilsonPairing.reflect,
    observable,reversal,ContinuousMap.coe_mk]

theorem kernelAt_nonneg (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    (i : ℕ × ℕ) (w : Raw C) (b : FrontOnly C (symmetric C) i.2 (p i.1) w) :
    0 ≤ kernelAt D p i w w := by
  have := C.probability
  have := C.invariantHaar
  exact reflection_positive C.haar _ (even_period c _ _) (observable D _ _ _ w)
    (fun U V h => b U V (h.mono subset_union_left))

theorem kernelAt_test (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    (i : ℕ × ℕ) (a : ℝ) {x y z w : Raw C}
    (bx : FrontOnly C (symmetric C) i.2 (p i.1) x)
    (by' : FrontOnly C (symmetric C) i.2 (p i.1) y)
    (bz : FrontOnly C (symmetric C) i.2 (p i.1) z)
    (bw : FrontOnly C (symmetric C) i.2 (p i.1) w) :
    0 ≤ WilsonHankel.test (kernelAt D p i) a x y z w := by
  have := C.probability
  have := C.invariantHaar
  have := compact g
  have := countable g
  let N := i.2
  let m := p i.1
  let l := C.period m * C.denominator N
  let ν := wilsonLaw g l (C.beta N m) C.haar
  have : IsProbabilityMeasure ν := by
    unfold ν
    rw [law_eq]
    exact WilsonResampling.tilt_prob _ _ (WilsonResampling.density_pos _)
  let R := observable D (symmetric C) N m
  rw [show kernelAt D p i = fun u v => WilsonPairing.reflect ν (reversal g l) (R u) (R v) from rfl,
    WilsonPairing.realize]
  apply reflection_positive C.haar _ (even_period c _ _)
  intro U V h
  have j := h.mono subset_union_left
  simp only [R,N,m,observable,sub_apply,smul_apply,ContinuousMap.coe_mk,
    bx U V j,by' U V j,bz U V j,bw U V j]

end

section
open WilsonHankel

theorem reflection_form (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) : PositiveOn (kernel D T) (Future C) := by
  have ev := fun (x : Raw C) (hx : x ∈ Future C) =>
    front_eventually D c (symmetric_approx C) hp hx
  constructor
  · intro x hx
    exact ge_of_tendsto (kernel_limit D s hx hx)
      ((ev x hx).mono fun i hi => kernelAt_nonneg D c p i x hi)
  intro x hx y hy z hz w hw a
  have k (u v : Raw C) (hu : u ∈ Future C) (hv : v ∈ Future C) :=
    kernel_limit D s hu hv
  have j (u v b d : Raw C) (hu : u ∈ Future C) (hv : v ∈ Future C)
      (hb : b ∈ Future C) (hd : d ∈ Future C) :
      Tendsto (fun i => cross (kernelAt D p i) u v b d) latticeLimit
        (𝓝 (cross (kernel D T) u v b d)) :=
    ((k u b hu hb).sub (k u d hu hd)).sub ((k v b hv hb).sub (k v d hv hd))
  have t : Tendsto (fun i => WilsonHankel.test (kernelAt D p i) a x y z w) latticeLimit
      (𝓝 (WilsonHankel.test (kernel D T) a x y z w)) :=
    (((j x y x y hx hy hx hy).sub (tendsto_const_nhds.mul (j z w x y hz hw hx hy))).sub
      (tendsto_const_nhds.mul (j x y z w hx hy hz hw))).add
        (tendsto_const_nhds.mul (j z w z w hz hw hz hw))
  refine ge_of_tendsto t ?_
  filter_upwards [ev x hx,ev y hy,ev z hz,ev w hw] with i b d e f
  exact kernelAt_test D c p i a b d e f

end

section
open WilsonHankel

def shift (t : ℝ) (w : Raw C) : Raw C := move (WilsonTime.along t) w

theorem shift_time (t : ℝ) (x : Spacetime) :
    time (x + WilsonTime.along t) = time x + t := (along_add x t).1

theorem along_sum (s t : ℝ) :
    WilsonTime.along s + WilsonTime.along t = WilsonTime.along (s+t) := by
  ext i
  by_cases h : i = 3 <;> simp [WilsonTime.along,h]

theorem flip_sum (t : ℝ) (x : Spacetime) :
    flip (x + WilsonTime.along t) = flip x + WilsonTime.along (-t) := by
  ext i
  by_cases h : i = 3 <;> simp [flip,timeAxis,h,WilsonTime.along,add_comm]

theorem shift_zero (w : Raw C) : shift 0 w = w := by
  have e : WilsonTime.along 0 = 0 := by
    ext i
    simp [WilsonTime.along]
  simp [shift,move,e]

theorem shift_shift (s t : ℝ) (w : Raw C) : shift s (shift t w) = shift (t+s) w := by
  simp only [shift,move,List.map_map,Function.comp_def,add_assoc,along_sum]

theorem shift_append (t : ℝ) (u v : Raw C) : shift t (u++v) = shift t u ++ shift t v :=
  List.map_append

theorem reflect_shift (D : WilsonData B C) (t : ℝ) (w : Raw C) :
    reflected D (shift t w) = shift (-t) (reflected D w) := by
  let r : Spacetime × C.Token → Spacetime × C.Token := fun e => (flip e.1,D.starToken e.2)
  change ((shift t w).reverse.map r) = shift (-t) (w.reverse.map r)
  simp only [r,shift,move,← List.map_reverse,List.map_map,Function.comp_def,flip_sum]

theorem shifted_points (w : Raw C) (t : ℝ) :
    (shift t w).map Prod.fst = (w.map Prod.fst).map (fun x => x + WilsonTime.along t) := by
  simp only [shift,move,List.map_map,Function.comp_def]

theorem shift_future {w : Raw C} (e : w ∈ Future C) {t : ℝ} (h : 0 ≤ t) :
    shift t w ∈ Future C := by
  refine ⟨Good.move e.1 _,?_⟩
  intro x hx
  rw [shifted_points] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [shift_time]
  exact add_pos_of_pos_of_nonneg (e.2 y hy) h

theorem stationary_time (D : WilsonData B C) (s : Samples T p) {u : Raw C}
    (e : Good u) (t : ℝ) :
    ObservablePhases.read T none (shift t u) = ObservablePhases.read T none u :=
  stationary D s u e _

def tracePair (D : WilsonData B C) (T : Hierarchy C) (w : Raw C) (t : ℝ) :=
  kernel D T w (shift t w)

theorem path (D : WilsonData B C) (s : Samples T p) {w : Raw C} (hw : w ∈ Future C) :
    WilsonHankel.Path (kernel D T) (Future C) (tracePair D T w) (fun t => shift t w) := by
  refine ⟨fun _ a => shift_future hw a,?_⟩
  intro r t hr ht
  have e := disjoint_halves D (shift_future hw hr) (shift_future hw ht)
  unfold tracePair kernel
  rw [← stationary_time D s e r,shift_append,reflect_shift,shift_shift,neg_add_cancel,shift_zero,
    shift_shift,add_comm t r]

end

section
open WilsonHankel

theorem trace_integer (D : WilsonData B C) (l : Law D T)
    {w : Raw C} (h : w ∈ Future C) :
    BddAbove (range fun n : ℕ => tracePair D T w n) := by
  let b : SeparatedWord C := ⟨w,h.1⟩
  have t := l.trains 2 ![b,b] ![true,false]
  have e (n : ℕ) :
      train D ![b,b] ![true,false] n = reflected D w ++ shift n w := by
    simp [b,train,List.ofFn_succ,shift,move,WilsonTime.along,timeAxis,
      show (EuclideanSpace.single 3 (0:ℝ) : Spacetime) = 0 by ext i; simp]
  simp_rw [e] at t
  exact ((Complex.continuous_re.tendsto _).comp t).bddAbove_range

def pushPositive (t : ℝ) (x : Spacetime) :=
  if 0 < time x then x + WilsonTime.along t else x

theorem push_continuous (x : Spacetime) : Continuous (fun t => pushPositive t x) := by
  by_cases a : 0 < time x
  · simp only [pushPositive,ite_eq_left a]
    have c : Continuous WilsonTime.along := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
        (f := fun t : ℝ => (WilsonTime.along t).ofLp)
      apply continuous_pi
      intro i
      change Continuous fun t : ℝ => (PiLp.single 2 (Fin.last 3) t : Spacetime) i
      simp only [PiLp.single_apply]
      by_cases hi : i = Fin.last 3
      · simp only [ite_eq_left hi]
        exact continuous_id
      · simp only [ite_eq_right hi]
        exact continuous_const
    exact continuous_const.add c
  · simp only [pushPositive,ite_eq_right a]; exact continuous_const

def pushed (t : ℝ) (w : Raw C) : Raw C :=
  w.map fun z => (pushPositive t z.1,z.2)

theorem pushed_word (D : WilsonData B C) {w : Raw C} (h : w ∈ Future C) (t : ℝ) :
    pushed t (reflected D w ++ w) = reflected D w ++ shift t w := by
  rw [pushed,List.map_append]
  congr 1
  · have a (z : Spacetime × C.Token) (hz : z ∈ reflected D w) : ¬ 0 < time z.1 := by
      have b : z.1 ∈ (reflected D w).map Prod.fst := List.mem_map_of_mem hz
      rw [reflected_points] at b
      obtain ⟨y,hy,e⟩ := List.mem_map.mp b
      rw [← e,flip_time]
      exact not_lt_of_ge (neg_nonpos.mpr (h.2 y (List.mem_reverse.mp hy)).le)
    conv_rhs => rw [← List.map_id (reflected D w)]
    exact List.map_congr_left fun z hz => Prod.ext (ite_eq_right (a z hz)) rfl
  · exact List.map_congr_left fun z hz =>
      Prod.ext (ite_eq_left (h.2 z.1 (List.mem_map_of_mem hz))) rfl

def pathPoints (w : Raw C) (t : ℝ) : Points w.length :=
  WithLp.toLp 2 fun i => pushPositive t (w.get i).1

theorem pathPoints_continuous (w : Raw C) : Continuous (pathPoints w) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => push_continuous (w.get i).1)

theorem read_pushed (T : Hierarchy C) (w : Raw C) (t : ℝ) :
    ObservablePhases.read T none (pushed t w) =
      T.correlation none (fun i => T.project (w.get i).2) (pathPoints w t) := by
  have e : pushed t w = List.ofFn (fun i => (pushPositive t (w.get i).1,(w.get i).2)) := by
    unfold pushed
    conv_lhs => rw [← List.ofFn_get w]
    rw [List.map_ofFn]
    rfl
  rw [e]
  exact read_ofFn _ _ _

end

section
open WilsonHankel

theorem path_separated (w : Raw C) (t : ℝ) (h : Good (pushed t w)) :
    pathPoints w t ∈ WilsonFamily.separated _ := by
  have e : (pushed t w).map Prod.fst = List.ofFn (fun i => pushPositive t (w.get i).1) := by
    unfold pushed
    conv_lhs => rw [← List.ofFn_get w]
    simp only [List.map_ofFn,Function.comp_def]
  rw [Good,e,List.nodup_ofFn] at h
  exact h

theorem trace_continuous (D : WilsonData B C) (h : T.Reconstructed)
    {w : Raw C} (a : w ∈ Future C) :
    ContinuousOn (tracePair D T w) (Icc 0 1) := by
  let v := reflected D w ++ w
  have p : MapsTo (pathPoints v) (Icc 0 1) (WilsonFamily.separated v.length) := by
    intro t ht
    apply path_separated
    dsimp only [v]
    rw [pushed_word D a]
    exact disjoint_halves D a (shift_future a ht.1)
  have b := (h.smooth none (fun i : Fin v.length => T.project (v.get i).2)).continuousOn.comp
    (pathPoints_continuous v).continuousOn p
  apply (Complex.continuous_re.comp_continuousOn b).congr
  intro t _
  change tracePair D T w t = (T.correlation none (fun i => T.project (v.get i).2) (pathPoints v t)).re
  rw [← read_pushed]
  dsimp only [v]
  rw [pushed_word D a]
  rfl

/-- Only a single, unselected, reflected word is used. The physical
step is common to all words including all finite products. -/
def LateDrop (D : WilsonData B C) (T : Hierarchy C) (r : ℝ) :=
  ∀ w ∈ Future C, WilsonMoments.Halves (series (tracePair D T w) r)

def scalarRead (C : WilsonFamily g) (D : WilsonData B C) (p : ℕ → ℕ)
    (r : ℝ) (w : Raw C) (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  (readSite C p (reflected D w ++ shift (n*r) w) i).re

def LatticeDrop (D : WilsonData B C) (p : ℕ → ℕ) (r : ℝ) :=
  ∀ w ∈ Future C, lateTests latticeLimit (scalarRead C D p r w)

theorem drop_iff (D : WilsonData B C) (s : Sampled T p) {r : ℝ} (hr : 0 ≤ r) :
    LatticeDrop D p r ↔ LateDrop D T r := by
  unfold LatticeDrop LateDrop
  refine forall_congr' fun w => forall_congr' fun hw => late_iff ?_
  intro n
  have k := disjoint_halves D hw (shift_future hw (mul_nonneg (Nat.cast_nonneg n) hr))
  exact (Complex.continuous_re.tendsto _).comp (read_limit s _ k)

end

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.samples
#print axioms WilsonPublicCheck.Reflected.stationary
#print axioms WilsonPublicCheck.Reflected.strip_eventually
#print axioms WilsonPublicCheck.Reflected.kernel_limit
#print axioms WilsonPublicCheck.Reflected.reflection_form
#print axioms WilsonPublicCheck.Reflected.path
#print axioms WilsonPublicCheck.Reflected.trace_continuous
#print axioms WilsonPublicCheck.Reflected.drop_iff
