import math.AngularCover
import math.BTZChart

/-!
# The angular quotient of the open exterior
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

abbrev Cylinder := Circle × ℝ × ℝ

def exterior (k l : ℝ) : Set Cylinder := {p | k+l < p.2.2}

def wrap (k l : ℝ) : outside k l → exterior k l :=
  (exterior k l).restrictPreimage AngularCover.project

theorem wrap_covering (k l : ℝ) : IsCoveringMap (wrap k l) :=
  AngularCover.covering.restrictPreimage (exterior k l)

theorem wrap_onto (k l : ℝ) : Function.Surjective (wrap k l) := by
  rintro ⟨p,hp⟩
  obtain ⟨q,rfl⟩ := AngularCover.onto p
  exact ⟨⟨q,hp⟩,rfl⟩

variable {k l : ℝ}

/-- The angular quotient is an actual covering of a Hausdorff cylinder. -/
def collapse (hk : 0 ≤ k) (hl : 0 ≤ l) := wrap k l ∘ (exteriorChart hk hl).symm

theorem regular (hk : 0 ≤ k) (hl : 0 ≤ l) :
    IsCoveringMap (collapse hk hl) ∧ Function.Surjective (collapse hk hl) ∧
      Topology.IsQuotientMap (collapse hk hl) ∧ T2Space (exterior k l) := by
  have c : IsCoveringMap (collapse hk hl) :=
    (wrap_covering k l).comp_homeomorph (exteriorChart hk hl).symm
  have s : Function.Surjective (collapse hk hl) :=
    (wrap_onto k l).comp (exteriorChart hk hl).symm.surjective
  exact ⟨c,s,c.isQuotientMap s,inferInstance⟩

def translatePoint (s : ℝ) (p : outside k l) : outside k l :=
  ⟨(p.val.1+s,p.val.2),p.2⟩

theorem translation (hk : 0 ≤ k) (hl : 0 ≤ l) (s : ℝ) (p : outside k l) :
    ((exteriorChart hk hl) (translatePoint s p)).val =
      orbit (hill (k^2)) (hill (l^2)) ((exteriorChart hk hl) p).val s :=
  (acts k l s p.val).symm

theorem wrap_fibers (p q : outside k l) :
    wrap k l p = wrap k l q ↔ ∃ j : ℤ, p = translatePoint (j*(2*π)) q := by
  rw [← Subtype.val_inj]
  change AngularCover.project p.val = AngularCover.project q.val ↔ _
  rw [AngularCover.periods]
  constructor
  · rintro ⟨e,j,h⟩
    exact ⟨j,Subtype.ext (Prod.ext h e)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨rfl,j,rfl⟩

/-- Precisely the integer powers of the angular holonomy give the fibers. -/
theorem quotient_orbits (hk : 0 ≤ k) (hl : 0 ≤ l) (X Y : region k l) :
    collapse hk hl X = collapse hk hl Y ↔
      ∃ j : ℤ, X.val = orbit (hill (k^2)) (hill (l^2)) Y.val (j*(2*π)) := by
  obtain ⟨p,rfl⟩ := (exteriorChart hk hl).surjective X
  obtain ⟨q,rfl⟩ := (exteriorChart hk hl).surjective Y
  simp only [collapse,Function.comp_apply,Homeomorph.symm_apply_apply,wrap_fibers,
    ← translation hk hl,Subtype.val_inj, (exteriorChart hk hl).injective.eq_iff]

def turn (hk : 0 ≤ k) (hl : 0 ≤ l) (X : region k l) (s : ℝ) : region k l :=
  ⟨orbit (hill (k^2)) (hill (l^2)) X.val s, invariant hk hl X.2 s⟩

def liftedAngle (hk : 0 ≤ k) (hl : 0 ≤ l) (X : region k l) :=
  ((exteriorChart hk hl).symm X).val.1

theorem angle_turn (hk : 0 ≤ k) (hl : 0 ≤ l) (X : region k l) (s : ℝ) :
    liftedAngle hk hl (turn hk hl X s) = liftedAngle hk hl X + s := by
  obtain ⟨p,rfl⟩ := (exteriorChart hk hl).surjective X
  have e : turn hk hl (exteriorChart hk hl p) s =
      exteriorChart hk hl (translatePoint s p) := Subtype.ext (translation hk hl s p).symm
  rw [e,liftedAngle,liftedAngle,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rfl

theorem free (hk : 0 ≤ k) (hl : 0 ≤ l) (X : region k l) (j : ℤ) :
    turn hk hl X (j*(2*π)) = X ↔ j = 0 := by
  constructor
  · intro h
    have e := angle_turn hk hl X (j*(2*π))
    rw [h] at e
    have hj : (j:ℝ)*(2*π) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp hj).resolve_right (by positivity)
  · rintro rfl
    apply Subtype.ext
    simp [turn,orbit_zero]

theorem properly_discontinuous (hk : 0 ≤ k) (hl : 0 ≤ l)
    {K : Set (region k l)} (hc : IsCompact K) :
    {j : ℤ | ∃ X ∈ K, turn hk hl X (j*(2*π)) ∈ K}.Finite := by
  have h := hc.image (show Continuous (liftedAngle hk hl) from
    (continuous_subtype_val.comp (exteriorChart hk hl).symm.continuous).fst)
  obtain ⟨A,hA⟩ := h.bddBelow
  obtain ⟨B,hB⟩ := h.bddAbove
  have bounds (X) (hX : X ∈ K) : A ≤ liftedAngle hk hl X ∧ liftedAngle hk hl X ≤ B :=
    ⟨hA ⟨X,hX,rfl⟩,hB ⟨X,hX,rfl⟩⟩
  refine (finite_Icc ⌈(A-B)/(2*π)⌉ ⌊(B-A)/(2*π)⌋).subset ?_
  rintro j ⟨X,hX,hY⟩
  have z := bounds _ hY
  rw [angle_turn] at z
  rw [mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> linarith [bounds X hX]

end
end Theory.BTZQuotient
