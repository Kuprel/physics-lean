import FromAxioms.WilsonTiles

/-!
# Area law for a rectangle in a finite open lattice

In axial tree gauge take plaquette coordinates in each parallel plane.
Their ordered partial products are the horizontal links. A transverse
plaquette contains two horizontal links at the same height, in opposite
orientations, and two spectator links. The spectator-only part of the
action is arbitrary.
-/
namespace FromAxioms.Wilson
noncomputable section
open MeasureTheory
variable {G n Z E D : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [Fintype n] [DecidableEq n] [Nonempty n] [DecidableEq Z] [Fintype Z]
  [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
  (R : Colour G n) (z : Z) {w h : ℕ}

abbrev Tiles (w h : ℕ) := Fin w × Fin h
abbrev Grid (w h : ℕ) (Z G E : Type*) := Box (Tiles w h) Z G E

def tiles (w h : ℕ) := List.finRange w ×ˢ List.finRange h

def row (a : Fin w) (j : ℕ) : List (Tiles w h) :=
  ((List.finRange h).take j).map (fun b => (a,b))

def bond (a : Fin w) (j : ℕ) : C(Grid w h Z G E,G) :=
  line z (row a j)

omit [Fintype Z] [DecidableEq Z] [IsTopologicalGroup E] [Group E] in
theorem top (p : Grid w h Z G E) :
    line z (tiles w h) p = ((List.finRange w).map fun a => bond z a h p).prod := by
  unfold tiles
  induction List.finRange w with
  | nil => simp [line]
  | cons a t ih =>
    rw [List.product_cons,List.map_cons,List.prod_cons,← ih]
    simp [bond,row,line,List.map_map,Function.comp_def]
    rw [List.take_of_length_le (by simp)]

omit [Fintype Z] [DecidableEq Z] [IsTopologicalGroup E] [Group E] in
theorem difference (p : Grid w h Z G E) (a : Fin w) (b : Fin h) :
    (bond z a b.val p)⁻¹ * bond z a (b.val+1) p = p.1 (a,b) z := by
  have e : (List.finRange h).take (b.val+1) = (List.finRange h).take b.val ++ [b] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  simp [bond,line,row,e]

structure Side (w h : ℕ) (Z G E : Type*) [TopologicalSpace G] [TopologicalSpace E] where
  a : Fin w
  j : Fin (h+1)
  y : Z
  y' : Z
  right : C(E,G)
  left : C(E,G)

def cross (s : Side w h Z G E) : C(Grid w h Z G E,ℝ) :=
  ⟨fun p => R.χ (bond s.y s.a s.j.val p * s.right p.2 *
    (bond s.y' s.a s.j.val p)⁻¹ * s.left p.2), by fun_prop⟩

omit [Nonempty n] [Fintype Z] [DecidableEq Z] [IsTopologicalGroup E] in
theorem cross_fixed (s : Side w h Z G E) (i : Tiles w h) (p : Grid w h Z G E) :
    cross R s (shift i (fun _ => R.z) * p) = cross R s p := by
  have hp : (shift i (fun _ => R.z) * p).2 = p.2 := by simp [shift]
  simp only [cross,ContinuousMap.coe_mk,bond,hp]
  by_cases hi : i ∈ (row s.a s.j.val : List (Tiles w h))
  · have hl : (row s.a s.j.val : List (Tiles w h)).Nodup :=
      (List.Nodup.map (by intro x y he;exact (Prod.mk.inj he).2) (List.nodup_finRange h).take)
    rw [line_hit s.y hl hi R.central,line_hit s.y' hl hi R.central,mul_inv_rev]
    simp only [← mul_assoc]
    rw [mul_assoc R.z, mul_assoc R.z, (R.central _).eq,mul_inv_cancel_right]
  · rw [line_skip s.y hi,line_skip s.y' hi]


variable [Fintype D] (S : D → Side w h Z G E) (B : C(E,ℝ))

def remainderAction : C(Grid w h Z G E,ℝ) :=
  B.comp ⟨Prod.snd,continuous_snd⟩ + ∑ d, cross R (S d)

omit [Nonempty n] [Fintype Z] [DecidableEq Z] [IsTopologicalGroup E] in
theorem fixed (i : Tiles w h) (p : Grid w h Z G E) :
    remainderAction R S B (shift i (fun _ => R.z) * p) = remainderAction R S B p := by
  simp only [remainderAction,ContinuousMap.add_apply,ContinuousMap.sum_apply,cross_fixed,
    ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  simp [shift]

variable [CompactSpace G] [CompactSpace E] [MeasurableSpace G] [MeasurableSpace E]
  [BorelSpace G] [BorelSpace E] [SecondCountableTopology G] [SecondCountableTopology E]
  (μ : Measure (Grid w h Z G E)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
variable (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- The constant exp(-β times the number of plaquettes) cancels in
the ratio. The action in the exponent is the sum of normalized real
traces, with coupling β. -/
def rectangle (β : ℝ) := loopMean μ (loop R z (tiles w h)) (remainderAction R S B)
  (column R) (tiles w h).toFinset β

open Filter Topology in
/-- For any fixed open rectangle, the exponent is the area in lattice
units. The error is absolute and uniform in a neighbourhood of zero
coupling parameter β, with a constant allowed to depend on the box. -/
theorem rectangle_bound :
    0 < R.coeff ν ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in 𝓝 0,
      |rectangle R z S B μ β - (β * R.coeff ν)^(w*h)| ≤ C * |β|^(w*h+1) := by
  have h₁ := area R z μ ν (tiles w h)
    ((List.nodup_finRange w).product (List.nodup_finRange h))
    (remainderAction R S B) (fun i _ => fixed R S B i)
  obtain ⟨C,hC,hb⟩ := h₁.exists_pos
  refine ⟨R.positive ν,C,hC,?_⟩
  simpa only [rectangle,tiles,List.length_product,List.length_finRange,norm_pow,Real.norm_eq_abs]
    using hb.bound


end
end FromAxioms.Wilson
