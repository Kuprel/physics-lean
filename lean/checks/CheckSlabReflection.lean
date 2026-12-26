import CheckQuarter

/-!
# Reflecting a closed Wilson slab

The end planes include tangential links. In the normal direction the
last base point is one step earlier. No divisibility by four is needed.
The change in the base point of a reversed normal link is essential.
-/
namespace WilsonPublicCheck.SlabReflection
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set YangMills Wilson Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {l : ℕ+} {s t : ℕ} {a : C(Configuration g l,ℂ)}

theorem extend (h : s ≤ t) (u : InSlab s a) : InSlab t a := by
  intro U V e
  apply u _ _ (e.mono ?_)
  rintro ⟨x,i⟩ m
  by_cases b : i = timeAxis
  · subst i
    exact (temporal_closed t x).mpr (((temporal_closed s x).mp m).trans_le h)
  exact (spatial_closed t x b).mpr (((spatial_closed s x b).mp m).trans h)

theorem spatial (x : Site l) {i : Axis} (b : i ≠ timeAxis) (p : height x ≤ s)
    (h : s < l.val) :
    height (origin i x + jump l s) = s - height x := by
  have eq : (origin i x + jump l s) timeAxis = ((s - height x : ℕ) : ZMod l.val) := by
    rw [Nat.cast_sub p]
    simp only [origin,ite_eq_right b,timeMirror,Pi.add_apply,ite_true,jump,Pi.single_eq_same,
      height,ZMod.natCast_zmod_val]
    abel
  change ((origin i x + jump l s) timeAxis).val = _
  rw [eq,ZMod.val_natCast_of_lt (by omega)]

theorem normal (x : Site l) (p : height x < s) (h : s < l.val) :
    height (origin timeAxis x + jump l s) = s - (height x + 1) := by
  have eq : (origin timeAxis x + jump l s) timeAxis =
      ((s - (height x + 1) : ℕ) : ZMod l.val) := by
    rw [Nat.cast_sub p]
    simp only [origin,ite_true,timeMirror,Pi.add_apply,Pi.sub_apply,jump,Pi.single_eq_same,
      unitStep,height,Nat.cast_succ,ZMod.natCast_zmod_val]
    abel
  change ((origin timeAxis x + jump l s) timeAxis).val = _
  rw [eq,ZMod.val_natCast_of_lt (by omega)]

theorem reflects (h : s < l.val) (u : InSlab s a) :
    InSlab s (a.comp ((reversal g l).comp (advance g l s))) := by
  intro U V e
  apply u
  rintro ⟨x,i⟩ m
  have d : (origin i x + jump l s,i) ∈ front l s ∪ walls l s := by
    by_cases b : i = timeAxis
    · subst i
      have r := (temporal_closed s x).mp m
      rw [temporal_closed,normal x r h]
      omega
    have r := (spatial_closed s x b).mp m
    rw [spatial_closed _ _ b,spatial x b r h]
    omega
  change timeMirrorLinks (advance g l s U) (x,i) = timeMirrorLinks (advance g l s V) (x,i)
  have w : advance g l s U (bonds l (x,i)) = advance g l s V (bonds l (x,i)) := e d
  rw [mirror_link,mirror_link,w]

theorem keeps {j : Axis} (hj : j ≠ timeAxis) (x : Site l) (i : Axis) (k : ℕ) :
    (origin i x + jump l k) j = x j := by
  by_cases b : i = timeAxis
  · subst i
    simp [origin,timeMirror,hj,jump,unitStep,Pi.single_eq_of_ne]
  simp [origin,b,timeMirror,hj,jump,Pi.single_eq_of_ne]

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.extend
#print axioms WilsonPublicCheck.SlabReflection.spatial
#print axioms WilsonPublicCheck.SlabReflection.normal
#print axioms WilsonPublicCheck.SlabReflection.reflects
#print axioms WilsonPublicCheck.SlabReflection.keeps
