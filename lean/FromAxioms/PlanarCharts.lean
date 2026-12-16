import FromAxioms.PositiveBraids
import FromAxioms.CrossingTransport
import FromAxioms.ParticleConfigurations

/-!
# Reading a braid from a continuous motion

Sort first from left to right and break ties from top to bottom.
In the chart of an order `v`, every vertical tie in the first coordinate
has that prescribed top-to-bottom order. These open charts include
simultaneous ties and cover all configurations. Near a configuration,
only labels tied there can change order. The positive braid from the
nearby order to `v` therefore factors through the order at that point.
-/

namespace FromAxioms.PlanarCharts

open Equiv Set Topology Filter ParticleConfigurations PositiveBraids ExchangePhases
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Config (n : ℕ) := Ordered (n+1) Plane
abbrev Positions (n : ℕ) := Fin (n+1) → Plane
abbrev Paths {X : Type*} [TopologicalSpace X] (x y : X) := Path.Homotopic.Quotient x y

variable {n : ℕ}

def zone (v : Rank n) : Set (Positions n) :=
  {x | ∀ i j, v i < v j → x i 0 ≠ x j 0 ∨ x j 1 < x i 1}

theorem zone_inj {v : Rank n} {x : Positions n} (h : x ∈ zone v) :
    Function.Injective x := by
  intro i j e
  apply v.injective
  rcases lt_trichotomy (v i) (v j) with a|a|a
  · simpa [e] using h i j a
  · exact a
  · simpa [e] using h j i a

private theorem coord (i : Fin (n+1)) (k : Fin 2) :
    Continuous (fun x : Config n => x.val i k) :=
  (PiLp.continuous_apply _ _ k).comp ((continuous_apply i).comp continuous_subtype_val)

theorem open_patch (v : Rank n) : IsOpen {x : Config n | x.val ∈ zone v} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y : Config n in 𝓝 x, ∀ i j, v i < v j →
    (y.val i 0 ≠ y.val j 0 ∨ y.val j 1 < y.val i 1)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : v i < v j
  · exact ((isOpen_ne_fun (coord i 0) (coord j 0)).union
      (isOpen_lt (coord j 1) (coord i 1))).eventually_mem (hx i j h) |>.mono
      fun _ hy _ => hy
  · exact Eventually.of_forall fun _ ij => (h ij).elim

private def key (z : Plane) := toLex (z 0, -z 1)

private theorem key_injective : Function.Injective key := by
  intro x y e
  have u := congrArg (fun z => (ofLex z).1) e
  have v := congrArg (fun z => (ofLex z).2) e
  ext i
  fin_cases i
  · exact u
  · exact neg_injective v

private def rankOf (A : Type) [Fintype A] [LinearOrder A] {m : ℕ}
    (h : Fintype.card A = m) : A ≃ Fin m := (Fintype.orderIsoFinOfCardEq A h).symm.toEquiv

private theorem rankOf_lt (A : Type) [Fintype A] [LinearOrder A] {m : ℕ}
    (h : Fintype.card A = m) (i j : A) : rankOf A h i < rankOf A h j ↔ i < j :=
  (Fintype.orderIsoFinOfCardEq A h).symm.lt_iff_lt

/-- Rank of each label, with a fixed convention at equal abscissas. -/
def order (x : Config n) : Rank n :=
  @rankOf (Fin (n+1)) _ (LinearOrder.lift' (key ∘ x.val) (key_injective.comp x.property)) _
    (Fintype.card_fin (n+1))

theorem order_lt (x : Config n) (i j : Fin (n+1)) :
    order x i < order x j ↔ x.val i 0 < x.val j 0 ∨
      x.val i 0 = x.val j 0 ∧ x.val j 1 < x.val i 1 := by
  have h : order x i < order x j ↔ key (x.val i) < key (x.val j) := by
    exact @rankOf_lt (Fin (n+1)) _ (LinearOrder.lift' (key ∘ x.val)
      (key_injective.comp x.property)) _ (Fintype.card_fin (n+1)) i j
  rw [h, Prod.Lex.lt_iff]
  simp [key]

theorem mem_order (x : Config n) : x.val ∈ zone (order x) := by
  intro i j h
  exact ((order_lt x i j).mp h).imp LT.lt.ne And.right

private theorem nearby (x : Config n) {v : Rank n} (hx : x.val ∈ zone v) :
    ∀ᶠ y in 𝓝 x, Between (order y) (order x) v := by
  change ∀ᶠ y in 𝓝 x, ∀ i j, order y i < order y j → v i < v j → order x i < order x j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  rcases lt_trichotomy (x.val i 0) (x.val j 0) with e|e|e
  · exact Eventually.of_forall fun _ _ _ => (order_lt x i j).mpr (.inl e)
  · exact Eventually.of_forall fun _ _ h =>
      (order_lt x i j).mpr (.inr ⟨e, (hx i j h).resolve_left (not_not.mpr e)⟩)
  · filter_upwards [(isOpen_lt (coord j 0) (coord i 0)).eventually_mem e] with y hy
    intro h _
    exact (h.not_ge ((order_lt y j i).mpr (.inl hy)).le).elim

def rule (n : ℕ) : CrossingTransport.Rule (Config n) (Rank n) (Braid (n+1)) where
  patch v := {x | x.val ∈ zone v}
  isOpen := open_patch
  atPoint := order
  mem := mem_order
  toCenter v x := simple (v * (order x)⁻¹)
  unit x := by simp
  agree v w x hx := by
    filter_upwards [nearby x hx.1, nearby x hx.2] with y hv hw
    rw [insert_order hv, insert_order hw, mul_inv_rev]
    group

theorem rank_ext {a b : Rank n} (h : ∀ i j, a i < a j ↔ b i < b j) : a = b := by
  have hmono : StrictMono (a * b⁻¹) := by
    intro i j e
    exact (h _ _).mpr (by simpa using e)
  exact mul_inv_eq_one.mp (Equiv.ext fun i => congrFun hmono.eq_id i)

theorem order_smul (s : Rank n) (x : Config n) : order (s • x) = order x * s⁻¹ := by
  apply rank_ext
  intro i j
  rw [order_lt, Perm.mul_apply, Perm.mul_apply, order_lt]
  rfl

theorem zone_smul (s : Rank n) {x : Config n} {v : Rank n} (hx : x.val ∈ zone v) :
    (s • x).val ∈ zone (v * s⁻¹) := fun i j h => hx (s⁻¹ i) (s⁻¹ j) h

/-- Concatenation commutes with applying a continuous map. -/
theorem map_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} (p : Paths x y) (q : Paths y z) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
        Path.map_trans]

theorem weight_piece {x y : Config n} (p : Path x y) {v : Rank n}
    (hp : ∀ t, (p t).val ∈ zone v) :
    (rule n).weight (Path.Homotopic.Quotient.mk p) =
      (simple (v * (order y)⁻¹))⁻¹ * simple (v * (order x)⁻¹) :=
  (rule n).weight_piece _ v hp

theorem weight_smul {x y : Config n} (s : Rank n) (p : Paths x y) :
    (rule n).weight (p.map ⟨fun z => s • z, continuous_const_smul _⟩) = (rule n).weight p := by
  let f : C(Config n, Config n) := ⟨fun z => s • z, continuous_const_smul _⟩
  refine (rule n).induction_path (fun {_ _} q =>
    (rule n).weight (q.map f) = (rule n).weight q) ?_ ?_ p
  · intro x y p i hp
    rw [← Path.Homotopic.Quotient.mk_map, weight_piece _ (fun t => zone_smul s (x := p t)
      (v := i) (hp t)), weight_piece _ (v := i) hp]
    change (simple (_ * (order (s • y))⁻¹))⁻¹ * simple (_ * (order (s • x))⁻¹) = _
    simp [order_smul, ← mul_assoc]
  · intro x y z p q hp hq
    rw [map_trans, (rule n).weight_trans, (rule n).weight_trans, hp, hq]

end
end FromAxioms.PlanarCharts
