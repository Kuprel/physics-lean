import math.Irreducible
import math.SectionApproximation
import math.SpectralMass
import math.WilsonAxes
import math.WilsonChain
import math.WilsonClustering
import math.WilsonDiffusion
import math.WilsonForms
import math.WilsonGluing
import math.WilsonHankel
import math.WilsonJet
import math.WilsonLaplace
import math.WilsonPower
import math.WilsonPurity
import math.WilsonRadial
import math.WilsonTime
/-!
# General facts used by the Wilson checks

The checks in `physics/yang-mills` are statements about the public Wilson definitions.
The facts here do not mention those definitions: counting on a finite box, limits of
lattice scales, elementary bounds and sums. The checks import them.
-/

set_option autoImplicit false

open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

namespace WilsonPublicCheck.Blocking

section
open Real
open scoped Classical
variable {β K : ℝ} {k : ℕ}

def retained (K : ℝ) (k n : ℕ) := (1 - exp (-(k * K))) ^ n

end

end WilsonPublicCheck.Blocking

namespace WilsonPublicCheck.Mirror

section
variable {l : ℕ+} {T : ℕ}

theorem half_positive (h : l.val = 2*T) : 0 < T := by
  have := l.pos
  omega

end

section
variable {l : ℕ+} {K : ℕ}

/-- Number of time steps to the nearer of the two reflection planes. -/
def gapTo (l : ℕ+) (K t : ℕ) :=
  min (min t (l.val-t)) ((K-t)+(t-K))

end

end WilsonPublicCheck.Mirror

namespace WilsonPublicCheck

/-- Step profile used to translate the right block of a product. -/
def stepTime (k : ℕ) {n : ℕ} (i : Fin n) : ℝ := if i.val < k then 0 else 1

theorem step_mono (k n : ℕ) : Monotone (stepTime k (n := n)) := by
  intro i j hij
  have a : i.val ≤ j.val := hij
  unfold stepTime
  split_ifs <;> norm_num
  omega

theorem along_scale (s t : ℝ) : t • WilsonTime.along s = WilsonTime.along (t*s) := by
  ext i
  by_cases h : i = Fin.last 3 <;> simp [WilsonTime.along,h]

section
variable {n : ℕ}

theorem strict_shift {y v : Fin n → ℝ} (hy : StrictMono y) (hv : Monotone v)
    {s : ℝ} (hs : 0 ≤ s) : StrictMono fun i => y i + s*v i :=
  fun _ _ hij => add_lt_add_of_lt_of_le (hy hij) (mul_le_mul_of_nonneg_left (hv hij.le) hs)

end

/-- First let the denominator index (second coordinate) go to infinity,
then pass to large physical periods (first coordinate). -/
def latticeLimit : Filter (ℕ × ℕ) := atTop.curry atTop

instance : latticeLimit.NeBot := by
  refine ⟨fun h => ?_⟩
  have e : ∀ᶠ _ in latticeLimit, False := by rw [h]; simp
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp e).exists
  exact hk.exists.choose_spec

/-- Separation is the last limit. The mesh is removed first at
each fixed period. -/
def copyLimit : Filter (ℕ × ℕ × ℕ) := atTop.curry latticeLimit

instance : copyLimit.NeBot := by
  refine ⟨fun h => ?_⟩
  have e : ∀ᶠ _ in copyLimit, False := by rw [h]; simp
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp e).exists
  exact hk.exists.choose_spec

end WilsonPublicCheck

namespace WilsonPublicCheck.Reflected

theorem along_sum (s t : ℝ) :
    WilsonTime.along s + WilsonTime.along t = WilsonTime.along (s+t) := by
  ext i
  by_cases h : i = 3 <;> simp [WilsonTime.along,h]

end WilsonPublicCheck.Reflected

namespace WilsonPublicCheck.Reflected.EuclideanData

section
variable {n : ℕ}

def joinFirst (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) (fun i => .inr i)
  left_inv u := by cases u <;> rfl
  right_inv i := by cases i using Fin.cases <;> rfl

end

end WilsonPublicCheck.Reflected.EuclideanData

namespace WilsonPublicCheck.Reflected

section
variable {n : ℕ}

def extendPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun i => (π i).succ)
  invFun := Fin.cases 0 (fun i => (π.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

end

end WilsonPublicCheck.Reflected

namespace WilsonPublicCheck

section
open SpectralMass

/-- The mass is the finite positive supremum of the admissible gap widths.
Boundedness is explicit because the real supremum is a total function. -/
def FiniteMass (S : Set ℝ) : Prop :=
  0 ∈ S ∧ S ⊆ Ici 0 ∧ (widths S).Nonempty ∧ BddAbove (widths S) ∧ 0 < sSup (widths S)

theorem finite_mass_target {G : Type} (M : G → Type*) (spec : (g : G) → M g → Set ℝ) :
    Theory.SpectralMass.massGap M spec ↔ ∀ g, ∃ T : M g, FiniteMass (spec g T) := by
  simp only [Theory.SpectralMass.massGap,FiniteMass,finite_mass_iff]

end

end WilsonPublicCheck

namespace WilsonPublicCheck.Mirror

section
variable {l : ℕ+} {L : ℕ}

theorem quarter_pos (h : l.val = 4*L) : 0 < L := by
  have := l.pos
  omega

end

section
open scoped Classical
open WilsonGluing WilsonPurity ComplexConjugate

def otherHalf {X : Type} (w : Eight X) : Eight X :=
  ((w.1.1.swap,w.1.2.swap),w.2.swap)

end

end WilsonPublicCheck.Mirror

namespace WilsonPublicCheck.Rectangle

theorem resize_add {m n : ℕ+} (h : m = n) (a b : ZMod m.val) :
    (((a+b).val : ℕ) : ZMod n.val) = (a.val : ZMod n.val) + (b.val : ZMod n.val) := by
  subst n
  simp

theorem rotate {n : ℕ} (k : Fin n) : WilsonChain.next k = finRotate n k := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    induction k using Fin.lastCases with
    | last => rw [WilsonChain.next_last,finRotate_last]
    | cast k =>
      rw [WilsonChain.next_cast]
      exact (finRotate_of_lt k.isLt).symm

section
variable {L : ℕ}

def edgeWeight (L k : ℕ) : ℝ :=
  if k = 0 ∨ k = L then 1/2 else if k < L then 1 else 0

theorem edgeWeight_split (a : 0 < L) (k : ℕ) :
    edgeWeight L k = ((if k < L then (1:ℝ) else 0) +
      (if 0 < k ∧ k ≤ L then 1 else 0))/2 := by
  unfold edgeWeight
  split_ifs <;> first | omega | norm_num

end

section
open WilsonBootstrap WilsonChain WilsonPurity ComplexConjugate
open scoped Classical
open Mirror
variable {l : ℕ+} {L : ℕ}

theorem next_interior (h : l.val = 4*L) (k : Fin l.val) :
    (0 < (WilsonChain.next k).val ∧ (WilsonChain.next k).val ≤ L) ↔ k.val < L := by
  have a := quarter_pos h
  change 0 < (k.val+1)%l.val ∧ (k.val+1)%l.val ≤ L ↔ _
  by_cases b : k.val + 1 < l.val
  · rw [Nat.mod_eq_of_lt b]
    omega
  rw [show k.val + 1 = l.val by omega,Nat.mod_self]
  omega

theorem edge_sum (h : l.val = 4*L) (R : Fin l.val → ℝ) :
    ∑ k, edgeWeight L k.val * R k = ∑ k, if k.val < L then
      (R k + R (WilsonChain.next k))/2 else 0 := by
  have r := Equiv.sum_comp (finRotate l.val)
    (fun k => if 0 < k.val ∧ k.val ≤ L then R k else 0)
  simp only [← rotate,next_interior h] at r
  have e (k : Fin l.val) : edgeWeight L k.val * R k =
      ((if k.val < L then R k else 0) +
      (if 0 < k.val ∧ k.val ≤ L then R k else 0))/2 := by
    rw [edgeWeight_split (quarter_pos h)]
    split_ifs <;> ring
  simp only [e,← Finset.sum_div,Finset.sum_add_distrib,← r]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp

end

section
variable {l : ℕ+} {L : ℕ}

def within (h : l.val = 4*L) (k : Fin L) : Fin l.val :=
  ⟨k.val,by omega⟩

theorem enumerate (h : l.val = 4*L) (f : Fin l.val → ℝ) :
    (∑ k, if k.val < L then f k else 0) = ∑ k : Fin L, f (within h k) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ => within h k)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.isLt⟩) ?_ ?_ (fun _ _ => rfl)
  · intro j _ k _ e
    exact Fin.ext (congrArg (@Fin.val l.val) e)
  · intro k hk
    exact ⟨⟨k.val,(Finset.mem_filter.mp hk).2⟩,Finset.mem_univ _,rfl⟩

theorem within_injective (h : l.val = 4*L) : Function.Injective (within h) :=
  fun _ _ e => Fin.ext (congrArg (@Fin.val l.val) e)

end

section
variable {l : ℕ+}

def inside {n : ℕ} (h : l.val = 4*(n+1)) (k : Fin n) : Fin l.val := within h k.succ

theorem inside_injective {n : ℕ} (h : l.val = 4*(n+1)) : Function.Injective (inside h) :=
  fun _ _ e => Fin.succ_injective _ (within_injective h e)

theorem within_succ {n : ℕ} (h : l.val = 4*(n+1)) (k : Fin n) :
    WilsonChain.next (within h k.castSucc) = inside h k := by
  apply Fin.ext
  change (k.val+1)%l.val = k.val+1
  exact Nat.mod_eq_of_lt (by omega)

end

section
open WilsonBootstrap WilsonChain WilsonPurity ComplexConjugate
open scoped Classical
open Mirror

theorem change_last {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (a b : Sheet X) (v : X → X) (m : MeasurePreserving v μ μ)
    (e : ∀ x y, a (x,y) = b (x,v y)) :
    glue μ a a = glue μ b b := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  simp only [glue_apply,e]
  have c : Continuous (fun u => b (x,u) * conj (b (y,u))) := by fun_prop
  have r := integral_map (μ := μ) m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at r
  exact r.symm

end

section
open WilsonBootstrap WilsonChain WilsonPurity ComplexConjugate
open scoped Classical
open Mirror
variable {l : ℕ+} {L : ℕ}

def halfSide (h : l.val = 4*L) : ℕ+ := ⟨2*L, Nat.mul_pos (by decide) (quarter_pos h)⟩

theorem halfSide_eq (h : l.val = 4*L) : 2 * halfSide h = l := by
  apply Subtype.ext
  change 2*(2*L) = l.val
  omega

end

end WilsonPublicCheck.Rectangle

namespace WilsonPublicCheck.Reflected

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

end WilsonPublicCheck.Reflected

namespace Theory.WilsonHankel

/-- Weight each second difference by its position in the sequence. -/
def weightedSecond (q : ℕ → ℝ) (i : ℕ) := ((i:ℝ)+1)*secondDiff q i

theorem partial_second (q : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, weightedSecond q i = q 0 - q m - m*(q m-q (m+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,weightedSecond,secondDiff,Nat.cast_succ]
    ring

theorem mul_slope_bound {q : ℕ → ℝ} (a : Antitone q)
    (h : ∀ i, 0 ≤ secondDiff q i) (n : ℕ) :
    (n:ℝ)*(q n-q (n+1)) ≤ 2*(q (n/2)-q n) := by
  have f (j : ℕ) (t : j ≤ n) : (j:ℝ)*(q n-q (n+1)) ≤ q (n-j)-q n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have u : DiscreteConvex q (n+1) := fun i _ => h i
      have e := u.slope (show n-(j+1) ≤ n from Nat.sub_le _ _) le_rfl
      rw [show n-(j+1)+1 = n-j by omega] at e
      rw [Nat.cast_succ]
      linarith only [ih (by omega),e]
  have m : (n:ℝ) ≤ 2*((n-n/2:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*(n-n/2) by omega)
  have b := f (n-n/2) (Nat.sub_le _ _)
  rw [show n-(n-n/2) = n/2 by omega] at b
  linarith only [b,mul_le_mul_of_nonneg_right m
    (sub_nonneg.mpr (a (Nat.le_succ n)))]

theorem sum_second {q : ℕ → ℝ} {L : ℝ}
    (h : ∀ i, 0 ≤ secondDiff q i) (l : Tendsto q atTop (𝓝 L)) :
    HasSum (weightedSecond q) (q 0 - L) := by
  obtain ⟨C,c⟩ := l.bddAbove_range
  have a : Antitone q := by
    refine convex_sparse (A := C) ?_ (Eventually.frequently (Eventually.of_forall ?_))
    · intro i
      have e := h i
      unfold secondDiff at e
      linarith only [e]
    · intro i
      exact c (mem_range_self (2*i))
  have v : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (m*2)] with i hi
    omega
  have j : Tendsto (fun n : ℕ => (n:ℝ)*(q n-q (n+1))) atTop (𝓝 0) := by
    have r : Tendsto (fun n : ℕ => 2*(q (n/2)-q n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sub_self,mul_zero] using
        (tendsto_const_nhds (x := (2:ℝ))).mul ((l.comp v).sub l)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
      (fun n => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (a (Nat.le_succ n))))
      (mul_slope_bound a h)
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => show 0 ≤ weightedSecond q i from mul_nonneg (by positivity) (h i)) _).mpr
  simp_rw [partial_second]
  simpa only [sub_zero] using ((tendsto_const_nhds (x := q 0)).sub l).sub j

end Theory.WilsonHankel

namespace WilsonPublicCheck.Reflected

section
variable {n : ℕ}

theorem physical_large {S D P n q : ℕ+} (d : 2*S.val ≤ P.val)
    (b : n.val ≤ S.val*D.val) (e : 2*q.val = P.val*D.val) :
    n ≤ q := by
  have := Nat.mul_le_mul_right D.val d
  rw [Nat.mul_assoc] at this
  change n.val ≤ q.val
  omega

end

end WilsonPublicCheck.Reflected

namespace WilsonPublicCheck.MatchedModel

/-- Send the cutoff to infinity first, the physical period next, and
the distance of the local probe last. -/
def lateBoxes := (atTop : Filter ℕ).curry latticeLimit

instance : lateBoxes.NeBot := by
  refine ⟨fun h => ?_⟩
  have b : ∀ᶠ _ in lateBoxes, False := by rw [h]; simp
  exact ((eventually_curry_iff.mp b).exists.choose_spec).exists.choose_spec

def stamp (n : ℕ) := 2 + 2*(n:ℝ)

theorem stamp_pos (n : ℕ) : 0 < stamp n := by unfold stamp; positivity

theorem stamp_next (n : ℕ) : stamp (n+1) = stamp n + 2 := by
  simp only [stamp,Nat.cast_succ]
  ring

theorem stamp_limit : Tendsto stamp atTop atTop :=
  tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))

end WilsonPublicCheck.MatchedModel

namespace WilsonPublicCheck.Spatial

def places (m L : ℕ) := (Finset.range m).image (fun j => j*L)

theorem places_card (m : ℕ) {L : ℕ} (q : 0 < L) : (places m L).card = m := by
  rw [places,Finset.card_image_of_injective _ (fun i j a => Nat.eq_of_mul_eq_mul_right q a),
    Finset.card_range]

theorem places_le {m L j : ℕ} (h : j ∈ places m L) : j ≤ m*L := by
  obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp h
  exact Nat.mul_le_mul_right _ (Finset.mem_range.mp a).le

end WilsonPublicCheck.Spatial

namespace WilsonPublicCheck.Blocking

section
variable {k : ℕ}

abbrev Strip (k : ℕ) := Fin k × Fin 5

end

section
variable {k : ℕ} {L : Type} [Group L]

def stemValue (V : Strip k → L) : ℕ → L
  | 0 => 1
  | i+1 => stemValue V i * if p : i < k then V (⟨i,p⟩,0) else 1

def loops (V : Strip k → L) (i : Fin k) :=
  stemValue V i.val * (V (i,1) * V (i,2) * (V (i,3))⁻¹ * (V (i,4))⁻¹) *
    (stemValue V i.val)⁻¹

theorem realize_loops (H : Fin k → L) : ∃ V : Strip k → L, loops V = H := by
  let V : Strip k → L := fun (i,j) => if j = 1 then H i else 1
  have z (j : ℕ) : stemValue V j = 1 := by
    induction j with
    | zero => rfl
    | succ j h =>
      by_cases q : j < k <;> simp [stemValue,h,q,V]
  refine ⟨V,?_⟩
  funext i
  rw [loops,z]
  simp [V]

end

section
variable {k : ℕ} {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

theorem stemValue_cont (k j : ℕ) : Continuous (fun V : Strip k → L => stemValue V j) := by
  induction j with
  | zero => exact continuous_const
  | succ j h =>
    by_cases q : j < k
    · simp only [stemValue,dite_eq_left q]
      exact h.mul (continuous_apply _)
    · simpa only [stemValue,dite_eq_right q,mul_one] using h

def loopMap (k : ℕ) (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] :
    C(Strip k → L,Fin k → L) :=
  ⟨loops,continuous_pi fun i => by
    unfold loops
    have h := stemValue_cont (L := L) k i.val
    fun_prop⟩

end

section
variable {k : ℕ}

def duration (k : ℕ) := 2*k+2

def evenSlot (j : Fin k) : Fin (2*k) := ⟨2*j.val,by omega⟩

def marked (k : ℕ) : Fin k ↪ Strip (2*k) where
  toFun j := (evenSlot j,1)
  inj' := by
    intro i j e
    change (evenSlot i, (1:Fin 5)) = (evenSlot j,1) at e
    have v := congrArg Fin.val (Prod.mk.inj e).1
    change 2*i.val=2*j.val at v
    exact Fin.ext (by omega)

end

section
variable {l : ℕ}

abbrev OptionStep (l : ℕ) := Option (Fin l × Bool)

end

section
open scoped Classical
open Real
variable {β C a : ℝ} {n l : ℕ}

theorem root_steps (b : 1 ≤ β) :
    ∃ n : ℕ, 0 < n ∧ β ≤ (n:ℝ)^2 ∧ (n:ℝ)^2 ≤ 4*β := by
  have q := Real.one_le_sqrt.mpr b
  let i := ⌈√β⌉₊
  have x : √β ≤ (i:ℝ) := Nat.le_ceil _
  have y : (i:ℝ) < √β + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  have z : 0 < (i:ℝ) := zero_lt_one.trans_le (q.trans x)
  have e := sq_sqrt (zero_le_one.trans b)
  refine ⟨i,by exact_mod_cast z,?_,?_⟩
  · nlinarith only [x,q,e]
  · nlinarith only [z,q,y,e]

end

section
open scoped Classical
open Real
variable {k : ℕ} {β C a : ℝ}

def outcome (k : ℕ) (C a : ℝ) := exp (-(k:ℝ)*(3*C^2)) * ((a/3^k)^2/32)

end

section
variable {k : ℕ} {β C a : ℝ} {n l : ℕ}

theorem outcome_le (p : 0 < β) (h : (n:ℝ)^2 ≤ 4*β) (b : 0 < n) :
    (a/3^k)^2/32/β ≤ (a/n/3^k)^2/8 := by
  have y : 0 < (n:ℝ)^2 := by positivity
  rw [div_right_comm a,div_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

def stripRate (k l : ℕ) (C a : ℝ) :=
  min 1 (outcome k C a / Fintype.card (Fin k → OptionStep l))

end

section
open scoped Classical
open Real
variable {k : ℕ} {β C a : ℝ} {n l : ℕ}

theorem stripRate_pos (k l : ℕ) (C : ℝ) (q : 0 < a) : 0 < stripRate k l C a := by
  have t : Nonempty (Fin k → OptionStep l) := ⟨fun _ => none⟩
  unfold stripRate outcome
  positivity

end

theorem enough_layers {R n : ℕ} (z : 0 < R) (l : R ≤ n) :
    (n : ℝ) ≤ 2*R*((n/R : ℕ) : ℝ) := by
  have q := Nat.mod_add_div n R
  have d := Nat.mod_lt n z
  have e := Nat.mul_le_mul_left R (Nat.one_le_div_iff z |>.mpr l)
  have t : n ≤ 2*R*(n/R) := by rw [mul_assoc]; omega
  exact_mod_cast t

end WilsonPublicCheck.Blocking

namespace WilsonPublicCheck.Width

section
open Theory Filter Topology Set Real
open WilsonLaplace WilsonInvariant WilsonAxes WilsonJet WilsonForms WilsonForms.Combo
variable {t : Index} {F : V → ℝ} {r : ℝ}

/-- Apply reflection positivity to a time derivative minus a multiple
of the original insertion. Both are placed at half the separation. -/
theorem clock_square (h : Regular t F) (w : PositiveTime t F)
    (p : 0 < r) (q : 0 < F (spine t r)) :
    D t F (spine t r) ^ 2 ≤ F (spine t r) * D t (D t F) (spine t r) := by
  let a := D t F (spine t r) / F (spine t r)
  have v := derived_pos h w (sub (atom (clock t,onRay t (r/2) (half_pos p))) a
    (atom ((((),none),none),onRay t (r/2) (half_pos p))))
  simp only [left,right,atom_pair,derived,kernel,joint,lifted,clock,
    Option.map_some,Option.map_none,op,mirror_axis,add_halves] at v
  change 0 ≤ D t (D t F) (spine t r) - a*D t F (spine t r) -
    a*(D t F (spine t r) - a*F (spine t r)) at v
  rw [show a*F (spine t r) = D t F (spine t r) from div_mul_cancel₀ _ q.ne',
    sub_self,mul_zero,sub_zero] at v
  unfold a at v
  field_simp at v
  linarith only [v]

theorem slope_falls (h : Regular t F) (w : PositiveTime t F)
    (q : ∀ r, 0 < r → 0 < F (spine t r)) :
    AntitoneOn (fun r => -D t F (spine t r) / F (spine t r)) (Ioi 0) := by
  apply WilsonRadial.decreasing (fun r p =>
    (spine_deriv (h.d t) p).neg.div (spine_deriv h p) (q r p).ne')
  intro r p
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  simp only [Pi.neg_apply]
  linarith only [clock_square h w p (q r p)]

end

end WilsonPublicCheck.Width

namespace WilsonPublicCheck.MatchedModel

section
open Theory Set Filter Topology Real
open WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected Reflected.EuclideanData
variable {d : ℝ}

def scaledDistance (d : ℝ) (n : ℕ) := sqrt (d*stamp n)

theorem scaledDistance_limit (p : 0 ≤ d) :
    Tendsto (fun n => scaledDistance d n ^ 2 / stamp n) atTop (𝓝 d) := by
  apply tendsto_const_nhds.congr
  intro n
  rw [scaledDistance,Real.sq_sqrt (mul_nonneg p (stamp_pos n).le),
    mul_div_cancel_right₀ _ (stamp_pos n).ne']

end

theorem identify_limit {X Y : Type} {L : Filter X} [L.NeBot] {K : Set Y}
    (v : X → Y → ℝ) (f g : Y → ℝ)
    (h : Tendsto (fun u : X × Y => v u.1 u.2 - f u.2) (L ×ˢ 𝓟 K) (𝓝 0))
    (k : ∀ z ∈ K, Tendsto (fun b => v b z) L (𝓝 (g z))) :
    Tendsto (fun u : X × Y => v u.1 u.2 - g u.2) (L ×ˢ 𝓟 K) (𝓝 0) := by
  apply h.congr'
  apply eventually_prod_principal_iff.mpr
  filter_upwards with b z hz
  have t : Tendsto (fun a : X => (a,z)) L (L ×ˢ 𝓟 K) :=
    tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => hz))
  have r : Tendsto (fun a => v a z - f z) L (𝓝 0) := h.comp t
  have w := tendsto_nhds_unique ((k z hz).sub_const (f z)) r
  rw [sub_eq_zero.mp w]

theorem ratio_error {R V A L ε : ℝ} (v : 0 < V) (l : 0 < L)
    (b : |R| ≤ V) (e : |R-A| < ε*L/2) (f : |V-L| < ε*L/2) :
    |R/V-A/L| < ε := by
  have a : |R/V| ≤ 1 := by rw [abs_div,abs_of_pos v,div_le_one v]; exact b
  rw [← mul_lt_mul_iff_of_pos_right l,← abs_of_pos l,← abs_mul,abs_of_pos l]
  rw [show (R/V-A/L)*L = R/V*(L-V) + (R-A) by field_simp; ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_sub_comm L V]
  linarith only [mul_le_of_le_one_left (abs_nonneg (V-L)) a,e,f]

section
variable {n : ℕ}

/-- The first sampled time at least three halves of the original one. -/
def comparisonIndex (n : ℕ) := (3*n+2)/2

theorem comparison_stamp (n : ℕ) :
    3/2*stamp n ≤ stamp (comparisonIndex n) ∧ stamp (comparisonIndex n) ≤ 3/2*stamp n + 1 := by
  have y : (3:ℝ)*n+1 ≤ 2*(comparisonIndex n:ℝ) := by
    exact_mod_cast (show 3*n+1 ≤ 2*comparisonIndex n by unfold comparisonIndex; omega)
  have z : 2*(comparisonIndex n:ℝ) ≤ 3*n+2 := by
    exact_mod_cast (show 2*comparisonIndex n ≤ 3*n+2 by unfold comparisonIndex; omega)
  unfold stamp
  constructor <;> linarith only [y,z]

end

section
open Theory Set Filter Topology Real
open WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data

theorem shell_profile {z : ℝ} (u : z ∈ Icc (3:ℝ) 4) : shape z ≤ -(4/75) := by
  have p : 1 - 2*z/3 + z^2/15 ≤ -(2/5) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr u.1) (sub_nonneg.mpr u.2),u.1]
  have b : exp 2 < 15/2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_lt_d9,exp_pos 1]
  have q : 2/15 ≤ exp (-z/2) := by
    apply le_trans _ (exp_le_exp.mpr (show -(2:ℝ) ≤ -z/2 by linarith only [u.2]))
    rw [exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (exp_pos _)]
    linarith only [b]
  unfold shape
  linarith only [mul_le_mul_of_nonneg_right p (exp_pos (-z/2)).le,q]

end

section
open Theory Set Filter Topology Real
open WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected
variable {n : ℕ}

def coneRadius (n : ℕ) := sqrt (9/10*(stamp n+2)^2)

theorem cone_sq (n : ℕ) : coneRadius n ^ 2 = 9/10*(stamp n+2)^2 :=
  sq_sqrt (by positivity)

theorem stamp_two (n : ℕ) : 2 ≤ stamp n := by
  unfold stamp
  exact le_add_of_nonneg_right (by positivity)

theorem cone_pos (n : ℕ) : 0 < coneRadius n := by
  have p := stamp_pos n
  unfold coneRadius
  positivity

theorem cone_lt (n : ℕ) : coneRadius n < stamp n + 2 := by
  have p := stamp_pos n
  rw [← sq_lt_sq₀ (cone_pos n).le (by positivity),cone_sq]
  linarith only [sq_pos_of_pos (show 0 < stamp n+2 by positivity)]

end

/-- Round up to the next time on the even grid. -/
def nextIndex (r : ℝ) := ⌈r / 2⌉₊ - 1

theorem nextIndex_bounds {r : ℝ} (p : 0 < r) :
    r ≤ stamp (nextIndex r) ∧ stamp (nextIndex r) < r+2 := by
  have h : 1 ≤ ⌈r / 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [stamp,nextIndex,Nat.cast_sub h,Nat.cast_one]
  constructor
  · linarith only [Nat.le_ceil (r/2)]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ r/2 by positivity)]

end WilsonPublicCheck.MatchedModel

namespace WilsonPublicCheck.Width

section
open Theory Set Filter Topology Real
open WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open WilsonForms WilsonForms.Combo WilsonJet
variable {i : Index} {F : V → ℝ}

theorem clock_positive (a : PositiveTime i F) (h : Regular i F) :
    PositiveTime i (D i (D i F)) := by
  have p : Positive (kernel (above i) (mirror i) (fun _ _ : Unit => F)) :=
    a.pull (fun x : Unit × above i => atom x.2)
  have z := (lift_positive (up_open i) above_add (fun _ _ => h) p).pull
    (fun x : above i => atom (((),some (axis i)),x))
  simpa only [atom_pair,kernel,lifted,Option.map_some,mirror_axis,op] using! z

end

end WilsonPublicCheck.Width

namespace WilsonPublicCheck.Mirror

/-- Moving the second plane changes the score by at most this amount.
The parameter q is the product of the two square budgets divided by
the square of the available number of steps. -/
def moveCost (q V : ℝ) := 2 * Real.sqrt (2*q*Real.sqrt V) + q

theorem moveCost_mono {q ε V K : ℝ} (hq : 0 ≤ q) (h : q ≤ ε) (v : V ≤ K) :
    moveCost q V ≤ moveCost ε K := by
  unfold moveCost
  have := hq.trans h
  gcongr

end WilsonPublicCheck.Mirror

namespace WilsonPublicCheck.Blocking

section
open scoped Classical
open Real
variable {w : ℝ}

theorem step_price {w : ℝ} (a : 0 ≤ w) (b : w ≤ 1/2) : exp (-(2*w))+w ≤ 1 := by
  rw [exp_neg,← one_div,← le_sub_iff_add_le,div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*w)) (by linarith : 0 ≤ 1-w))
  nlinarith

end

end WilsonPublicCheck.Blocking

namespace WilsonPublicCheck.MatchedModel

/-- Shift the measurement index only, leaving period and cutoff unchanged. -/
def laterBox (j : ℕ) (x : ℕ × ℕ × ℕ) := (x.1+j,x.2)

theorem laterBox_tendsto (j : ℕ) : Tendsto (laterBox j) lateBoxes lateBoxes := by
  intro s hs
  rw [Filter.mem_map]
  apply eventually_curry_iff.mpr
  exact (tendsto_add_atTop_nat j).eventually
    (eventually_curry_iff.mp (show ∀ᶠ x in lateBoxes, x ∈ s from hs))

end WilsonPublicCheck.MatchedModel

namespace WilsonPublicCheck.SideMirror

section
variable {l : ℕ+} {S c : ℝ}

theorem scalar_choice {x y A B C S K c : ℝ} (p : 0 < c) (e : c ≤ 1)
    (t : 0 ≤ C) (v : 0 ≤ S + K)
    (u : 0 ≤ 4*(A+B-2*C) - 4*(1+c)*x + (1+c)^2*(2*S-2*K))
    (w : 0 ≤ 4*c^2*(A+B+2*C) - 4*c*(1+c)*y + (1+c)^2*(2*S+2*K))
    (m : (1+2*c)*S ≤ x+y-A-B) :
    2*S - 2*K ≤ (4-4*c^2)*S := by
  have l : 4*c*(1+2*c)*S ≤ (1+c)*(2*S-2*K)*c + (1+c)*(2*S+2*K) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+c by positivity)
    linarith only [mul_nonneg p.le u,w,
      mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr e)) t,
      mul_le_mul_of_nonneg_left m (show 0 ≤ 4*c*(1+c) by positivity)]
  linarith only [l,mul_nonneg (sq_nonneg c) v]

end

end WilsonPublicCheck.SideMirror

namespace WilsonPublicCheck.Mirror

/-- A quantitative section cover needs only the pointwise square sum
of the centres. No cardinality factor is charged separately. -/
def SectionCover {X : Type} [TopologicalSpace X] [CompactSpace X]
    (F : C(X × X,ℂ)) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (m : ℕ) (b : Fin m → C(X,ℂ)) (B : ℝ),
    (∀ x, ∃ i, dist (F.curry x) (b i) < Real.sqrt ε) ∧
    (∀ y, ∑ i, ‖b i y‖^2 ≤ B) ∧ B/(n+1:ℝ)^2 ≤ ε

/-- If the cover condition fails, every net made of actual sections must
pay for either a large number of sections or a large kernel. -/
theorem cover_lower_bound {X : Type} [TopologicalSpace X] [CompactSpace X]
    {F : C(X × X,ℂ)} {n : ℕ} {ε : ℝ} (h : ¬SectionCover F n ε)
    {m : ℕ} {b : Fin m → C(X,ℂ)} (u : ∀ i, b i ∈ range F.curry)
    (c : ∀ x, ∃ i, dist (F.curry x) (b i) < Real.sqrt ε) :
    ε * (n+1:ℝ)^2 < m * ‖F‖^2 := by
  by_contra! t
  exact h ⟨m,b,_,c,fun y => by simpa using SectionApproximation.section_budget F u y,
    (div_le_iff₀ (by positivity)).mpr t⟩

end WilsonPublicCheck.Mirror

namespace WilsonPublicCheck.MatchedModel

section
open Theory Set Filter Topology Real
open WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

theorem margin_constant : (1:ℝ)/15000 < exp (-6)/35 := by
  have k : exp 1 < 273/100 := by linarith only [exp_one_lt_d9]
  have b := pow_lt_pow_left₀ k (exp_pos _).le (by decide : (6:ℕ) ≠ 0)
  rw [← exp_natCast_mul] at b
  norm_num at b
  rw [exp_neg,← one_div]
  field_simp
  linarith only [b]

end

end WilsonPublicCheck.MatchedModel

namespace WilsonPublicCheck.Blocking

def flagPlane : WilsonLocal.Plane := ⟨(0,1),by decide⟩

end WilsonPublicCheck.Blocking

namespace WilsonPublicCheck.WallLag

section
variable {ι : Type} [Fintype ι]

theorem row_bound (K : ι → ι → ℝ) (w : ι → ℝ) {R : ℝ}
    (sym : ∀ i j, K i j = K j i) (row : ∀ i, ∑ j, |K i j| ≤ R) :
    ∑ i, w i * (∑ j, w j * K i j) ≤ R * ∑ i, (w i)^2 := by
  have a : ∑ i, ∑ j, (w i)^2 * |K i j| ≤ R * ∑ i, (w i)^2 := by
    rw [mul_comm,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have b : ∑ i, ∑ j, (w j)^2 * |K i j| ≤ R * ∑ i, (w i)^2 := by
    rw [Finset.sum_comm]
    convert a using 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [sym i j]
  have c : 2 * (∑ i, w i * (∑ j, w j * K i j)) ≤
      (∑ i, ∑ j, (w i)^2 * |K i j|) + ∑ i, ∑ j, (w j)^2 * |K i j| := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rcases le_total 0 (K i j) with h|h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg (sq_nonneg (w i - w j)) h]
    rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (w i + w j)) h]
  linarith only [a,b,c]

end

end WilsonPublicCheck.WallLag
