import checks.CheckLoopReverse

/-!
# Reflection through two rows of time links

The two rows run from height T−1 to T and from the last height to
zero. Off the rows, bond reflection interchanges the two half-lattices.
Both endpoints of a crossing plaquette have their usual orientation
after the crossing links are fixed.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {l : ℕ+} {T : ℕ} (U : Configuration g l) (x : Site l)
attribute [local simp] disp_zero disp_one

def edge (T : ℕ) (x : Site l) : Prop := height x + 1 = T ∨ height x + 1 = l.val

def cuts (l : ℕ+) (T : ℕ) : Set (Link l) :=
  {e | e.2 = timeAxis ∧ edge T e.1}

def near (l : ℕ+) (T : ℕ) : Set (Link l) := {e | height e.1 < T}

theorem below : lower 1 x + unitStep l timeAxis = timeMirror x := by
  rw [lower,disp_one,sub_add_cancel]

theorem lower_below :
    lower 1 (x - unitStep l timeAxis) = lower 1 x + unitStep l timeAxis := by
  rw [lower,backward,disp_one,add_sub_cancel_right,below]

theorem lower_twice : lower 1 (lower 1 x) = x := by
  unfold lower; rw [disp_one,backward,twice,add_sub_cancel_right]

theorem flip_twice : flip 1 g l (flip 1 g l U) = U := by
  funext e
  rcases e with ⟨y,i⟩
  by_cases h : i = timeAxis
  · subst i
    rw [flip_time,flip_time,lower_below,lower_twice,add_sub_cancel_right,inv_inv]
  rw [flip_space _ _ _ h,flip_space _ _ _ h,lower_twice]

theorem flip_energy : wilsonEnergy (flip 1 g l U) = wilsonEnergy U :=
  (reflected_energy _).trans (shifted_energy U _)

theorem flip_prior (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (l : ℕ+) :
    MeasurePreserving (flip 1 g l) (productLaw l ν) (productLaw l ν) :=
  (reversal_prior ν l).comp (rearrange_haar ν (slide (-disp l timeAxis 1)))

theorem height_lt (x : Site l) : height x < l.val := ZMod.val_lt _

theorem lower_level (h : l.val = 2*T) : height (lower 1 x)+height x+1 = l.val := by
  have b := height_step h (lower 1 x)
  rw [below,mirror_height] at b
  have := height_lt x
  split at b <;> omega

theorem lower_end (h : l.val = 2*T) :
    height (lower 1 x - unitStep l timeAxis) + height x + 2 = l.val ∨
      height (lower 1 x - unitStep l timeAxis) = height x ∧ height x+1 = l.val := by
  have v := height_step h (lower 1 x - unitStep l timeAxis)
  rw [sub_add_cancel] at v
  have a := lower_level x h
  omega

theorem lower_edge (h : l.val = 2*T) :
    edge T (lower 1 x - unitStep l timeAxis) ↔ edge T x := by
  have v := lower_end x h
  unfold edge
  omega

theorem edge_next (h : l.val = 2*T) (p : 2 ≤ T) (a : edge T x) :
    ¬edge T (x+unitStep l timeAxis) := by
  have := height_step h x
  unfold edge at *
  omega

theorem edge_side (h : l.val = 2*T) (a : edge T x) :
    lower 1 (x+unitStep l timeAxis) = x := by
  have k : height (x+unitStep l timeAxis) = 0 ∨ height (x+unitStep l timeAxis) = T := by
    have := height_step h x
    have := height_lt (x+unitStep l timeAxis)
    unfold edge at a
    omega
  rw [lower,disp_one,fixed_site h _ k,add_sub_cancel_right]

theorem edge_space {i : Axis} (s : i ≠ timeAxis) :
    edge T (x+unitStep l i) ↔ edge T x := by simp only [edge,time_spatial x s]

theorem edge_zero (h : l.val = 2*T) : edge T (-unitStep l timeAxis) := by
  right
  have v := lower_level (0:Site l) h
  rw [lower_origin,disp_one,show height (0:Site l) = 0 by simp [height],add_zero] at v
  exact v

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.edge
#print axioms WilsonPublicCheck.Creutz.cuts
#print axioms WilsonPublicCheck.Creutz.near
#print axioms WilsonPublicCheck.Creutz.below
#print axioms WilsonPublicCheck.Creutz.lower_below
#print axioms WilsonPublicCheck.Creutz.lower_twice
#print axioms WilsonPublicCheck.Creutz.flip_twice
#print axioms WilsonPublicCheck.Creutz.flip_energy
#print axioms WilsonPublicCheck.Creutz.flip_prior
#print axioms WilsonPublicCheck.Creutz.height_lt
#print axioms WilsonPublicCheck.Creutz.lower_level
#print axioms WilsonPublicCheck.Creutz.lower_end
#print axioms WilsonPublicCheck.Creutz.lower_edge
#print axioms WilsonPublicCheck.Creutz.edge_next
#print axioms WilsonPublicCheck.Creutz.edge_side
#print axioms WilsonPublicCheck.Creutz.edge_space
#print axioms WilsonPublicCheck.Creutz.edge_zero
