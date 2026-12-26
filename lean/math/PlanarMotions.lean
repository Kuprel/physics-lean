import math.PlanarCharts
import math.PolygonalLoops

/-!
# Geometric representatives of positive braids

Each chart contracts onto a vertical column. An ordered configuration
can also be reached from the corresponding horizontal row by a segment
inside every chart containing it. We use these segments to compare
motions through different charts.
-/

namespace Theory.PlanarMotions

open Equiv Set ParticleConfigurations PositiveBraids PlanarCharts
noncomputable section

variable {n : ℕ} {a b c v : Rank n} {x y z : Config n}

def row (a : Rank n) : Config n :=
  ⟨fun i => !₂[((a i).val : ℝ), 0], by
    intro i j e
    have h : ((a i).val : ℝ) = (a j).val := congrArg (fun z : Plane => z 0) e
    exact a.injective (Fin.ext (Nat.cast_injective h))⟩

def column (v : Rank n) : Config n :=
  ⟨fun i => !₂[0, -((v i).val : ℝ)], by
    intro i j e
    have h : -((v i).val : ℝ) = -((v j).val : ℝ) := congrArg (fun z : Plane => z 1) e
    exact v.injective (Fin.ext (Nat.cast_injective (neg_injective h)))⟩

@[simp] theorem order_row (a : Rank n) : order (row a) = a := by
  apply rank_ext
  intro i j
  rw [order_lt]
  simp [row]

theorem row_mem (a v : Rank n) : (row a).val ∈ zone v := by
  intro i j hij
  left
  change ((a i).val : ℝ) ≠ (a j).val
  exact fun e => hij.ne (congrArg v (a.injective (Fin.ext (Nat.cast_injective e))))

theorem column_mem (v : Rank n) : (column v).val ∈ zone v := by
  intro i j hij
  right
  change -((v j).val : ℝ) < -((v i).val : ℝ)
  exact neg_lt_neg (Nat.cast_lt.mpr hij)

theorem star (v : Rank n) : StarConvex ℝ (column v).val (zone v) := by
  intro y hy r s hr hs e
  rcases hs.eq_or_lt with h|hs
  · subst s
    simp at e
    simpa [e] using column_mem v
  intro i j h
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hy i j h with hne|hlt
  · left
    change r * 0 + s * y i 0 ≠ r * 0 + s * y j 0
    exact fun eq => hne (mul_left_cancel₀ hs.ne' (add_left_cancel eq))
  · right
    have h₁ : (column v).val j 1 < (column v).val i 1 :=
      (column_mem v i j h).resolve_left (by simp [column])
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le hr)
      (mul_lt_mul_of_pos_left hlt hs)

def Inside (v : Rank n) (p : Path x y) : Prop := ∀ t, (p t).val ∈ zone v

theorem Inside.rev {p : Path x y} (h : Inside v p) : Inside v p.symm :=
  fun t => h (unitInterval.symm t)

theorem Inside.join {p : Path x y} {q : Path y z} (h : Inside v p) (k : Inside v q) :
    Inside v (p.trans q) := by
  intro t
  rw [Path.trans_apply]
  split
  · exact h _
  · exact k _

theorem Inside.unique {p q : Path x y} (hp : Inside v p) (hq : Inside v q) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  have sc : IsSimplyConnected (zone v) := by
    let _ := (star v).contractibleSpace ⟨_, column_mem v⟩
    unfold IsSimplyConnected
    infer_instance
  exact Path.Homotopic.Quotient.eq.mpr
    (PolygonalLoops.inside (S := {x | Function.Injective x}) (T := zone v)
      (fun _ h => zone_inj h) sc p q hp hq)

def straight (x y : Config n) (h : ∀ z ∈ segment ℝ x.val y.val, Function.Injective z) :
    Path x y where
  toFun t := ⟨Path.segment x.val y.val t, h _ (by rw [← Path.range_segment]; exact ⟨t,rfl⟩)⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

theorem straight_in {h} (hs : segment ℝ x.val y.val ⊆ zone v) :
    Inside v (straight x y h) := by
  intro t
  apply hs
  rw [← Path.range_segment]
  exact ⟨t,rfl⟩

private theorem from_column (hx : x.val ∈ zone v) :
    segment ℝ (column v).val x.val ⊆ zone v :=
  starConvex_iff_segment_subset.mp (star v) hx

/-- Simple positive motion from order a to order b. -/
def positive (a b : Rank n) : Path (row a) (row b) :=
  let r (c : Rank n) := straight (column b) (row c)
    (fun _ h => zone_inj (from_column (row_mem c b) h))
  (r a).symm.trans (r b)

theorem positive_in (a b : Rank n) : Inside b (positive a b) :=
  (straight_in (from_column (row_mem a b))).rev.join (straight_in (from_column (row_mem b b)))

private theorem approach_segment (hx : x.val ∈ zone v) :
    segment ℝ (row (order x)).val x.val ⊆ zone v := by
  rintro _ ⟨r,s,hr,hs,e,rfl⟩
  rcases hr.eq_or_lt with h|hr
  · subst r
    simp at e
    simpa [e] using hx
  intro i j h
  left
  have increasing (k l) (hk : order x k < order x l) :
      (r • (row (order x)).val + s • x.val) k 0 <
      (r • (row (order x)).val + s • x.val) l 0 := by
    have u : x.val k 0 ≤ x.val l 0 := ((order_lt x k l).mp hk).elim
      LT.lt.le (fun e => e.1.le)
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hk) hr)
      (mul_le_mul_of_nonneg_left u hs)
  rcases ((order x).injective.ne (v.injective.ne_iff.mp h.ne)).lt_or_gt with e|e
  · exact (increasing _ _ e).ne
  · exact (increasing _ _ e).ne'

def approach (x : Config n) : Path (row (order x)) x :=
  straight _ _ fun _ h => zone_inj (approach_segment (mem_order x) h)

theorem approach_in (hx : x.val ∈ zone v) : Inside v (approach x) :=
  straight_in (approach_segment hx)

private def diagonal (b : Rank n) : Config n :=
  ⟨fun i => !₂[((b i).val : ℝ), -((b i).val : ℝ)], by
    intro i j e
    have h : ((b i).val : ℝ) = (b j).val := congrArg (fun z : Plane => z 0) e
    exact b.injective (Fin.ext (Nat.cast_injective h))⟩

private theorem through_diagonal (h : Between a b c) :
    segment ℝ (row a).val (diagonal b).val ⊆ zone c := by
  rintro _ ⟨r,s,hr,hs,e,rfl⟩
  rcases hs.eq_or_lt with t|hs
  · subst s
    simp at e
    simpa [e] using row_mem a c
  intro i j hc
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hb : b i < b j
  · right
    change r * 0 + s * -((b j).val : ℝ) < r * 0 + s * -((b i).val : ℝ)
    exact add_lt_add_right (mul_lt_mul_of_pos_left (neg_lt_neg (Nat.cast_lt.mpr hb)) hs) _
  · left
    have ne : i ≠ j := fun e => hc.ne (congrArg c e)
    have hb' := (le_of_not_gt hb).lt_of_ne (b.injective.ne ne.symm)
    have ha' := (le_of_not_gt (fun l => hb (h i j l hc))).lt_of_ne (a.injective.ne ne.symm)
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha'.le) hr)
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hb') hs)).ne'

/-- If an intermediate rank reverses no extra pairs, the first part
of the motion can take place in both charts simultaneously. -/
theorem bridge (h : Between a b c) :
    ∃ p : Path (row a) (row b), Inside b p ∧ Inside c p := by
  have hab : Between a b b := fun _ _ _ l => l
  have hbb : Between b b b := fun _ _ l _ => l
  have hbc : Between b b c := fun _ _ l _ => l
  let p := straight (row a) (diagonal b) (fun _ k => zone_inj (through_diagonal h k))
  let q := straight (row b) (diagonal b) (fun _ k => zone_inj (through_diagonal hbc k))
  refine ⟨p.trans q.symm, ?_, ?_⟩
  · exact (straight_in (through_diagonal hab)).join (straight_in (through_diagonal hbb)).rev
  · exact (straight_in (through_diagonal h)).join (straight_in (through_diagonal hbc)).rev

end
end Theory.PlanarMotions
