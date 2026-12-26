import checks.CheckLoopPaste

/-!
# Character kernels across the two cuts

With the time links on each cut fixed to one, the only interactions
between the two halves are normalized traces of a link times the
inverse of the corresponding reflected link. The same formula works
at the far cut because the real character is invariant under inversion.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WilsonTransfer
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ} (U V : Configuration g l)
  (x : Site l) {i j : Axis}

def acrossEdge (T : ℕ) (p : Face l) : Prop :=
  p.2.val.2 = timeAxis ∧ edge T p.1

def pin (T : ℕ) (p : Face l) : Link l :=
  (if height p.1 < T then p.1 else p.1 + unitStep l timeAxis,p.2.val.1)

def coupling (T : ℕ) (p : Face l) (U V : Configuration g l) :=
  if acrossEdge T p then (colour g).trace (U (pin T p) * (V (pin T p))⁻¹) else 0

theorem coupling_square (g : GaugeGroup) (T : ℕ) (p : Face l) :
    Squares (coupling (g:=g) T p) := by
  unfold coupling
  by_cases a : acrossEdge T p
  · simp only [ite_eq_left a]
    exact (colour g).squares (continuous_apply _)
  simp only [ite_eq_right a]
  exact Squares.constant le_rfl

theorem spatial_pair (h : l.val = 2*T) (s : i ≠ timeAxis) (e : edge T x) :
    let y := if height x < T then x else x + unitStep l timeAxis
    (colour g).trace (paste T U V (x,i) * (paste T U V (x+unitStep l timeAxis,i))⁻¹) =
      (colour g).trace (U (y,i) * (V (y,i))⁻¹) := by
  have a := edge_side x h e
  have b : lower 1 x = x + unitStep l timeAxis := by
    exact (congrArg (lower 1) a).symm.trans (lower_twice _)
  have v := height_step h x
  have p := half_positive h
  have y := height_lt (x+unitStep l timeAxis)
  unfold edge at e
  dsimp only
  split
  · rename_i q
    rw [paste_left U V q (fun u => (s u).elim),paste_right U V (by omega)
      (fun u => (s u).elim),flip_space _ _ _ s,a]
  rename_i q
  rw [paste_right U V (not_lt.mp q) (fun u => (s u).elim),paste_left U V (by omega)
    (fun u => (s u).elim),flip_space _ _ _ s,b,← (colour g).inverse (U _ * _)]
  simp only [mul_inv_rev,inv_inv]

theorem crossing_price (h : l.val = 2*T) {p : Face l} (a : acrossEdge T p) :
    cost (paste T U V) p + coupling T p U V = 1 := by
  rw [coupling,ite_eq_left a]
  rcases p with ⟨z,⟨⟨d,k⟩,b⟩⟩
  obtain ⟨rfl,e⟩ := (show k = timeAxis ∧ edge T z from a)
  have s := lower_spatial b
  simp only [cost,YangMills.plaquette,single_site,paste_cut _ _ ((edge_space z s).mpr e),
    paste_cut _ _ e,inv_one,mul_one,one_mul,spatial_pair U V z h s e,pin,sub_add_cancel]

theorem same_side (h : l.val = 2*T) (e : j = timeAxis → ¬edge T x) :
    height (x+unitStep l j) < T ↔ height x < T := by
  by_cases b : j = timeAxis
  · subst j
    have u := height_step h x
    have v := e rfl
    unfold edge at v
    omega
  rw [time_spatial _ b]

theorem noncrossing (h : l.val = 2*T) {p : Face l} (a : ¬acrossEdge T p) :
    cost (paste T U V) p = if height p.1 < T then cost U p else cost (flip 1 g l V) p := by
  rcases p with ⟨z,⟨⟨d,k⟩,b⟩⟩
  have s := lower_spatial b
  have u : k = timeAxis → ¬edge T z := fun y e => a ⟨y,e⟩
  have v : k = timeAxis → ¬edge T (z+unitStep l d) := fun y e => u y ((edge_space z s).mp e)
  have c := same_side z h u
  simp only
  split
  · rename_i p
    apply boundary_uses
    rintro _ (rfl|rfl|rfl|rfl)
    · exact paste_left _ _ p (fun y => (s y).elim)
    · exact paste_left _ _ (by rwa [time_spatial z s]) v
    · exact paste_left _ _ (c.mpr p) (fun y => (s y).elim)
    exact paste_left _ _ p u
  rename_i p
  have t := not_lt.mp p
  apply boundary_uses
  rintro _ (rfl|rfl|rfl|rfl)
  · exact paste_right _ _ t (fun y => (s y).elim)
  · exact paste_right _ _ (by rwa [time_spatial z s]) v
  · exact paste_right _ _ (not_lt.mp (mt c.mp p)) (fun y => (s y).elim)
  exact paste_right _ _ t u

def gluePrice (T : ℕ) (U V : Configuration g l) :=
  wilsonEnergy (paste T U V) + ∑ p : Face l, coupling T p U V

theorem glue_balance (h : l.val = 2*T) :
    gluePrice T U V + gluePrice T V U = gluePrice T U U + gluePrice T V V := by
  simp only [gluePrice,Mirror.energy,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases e : acrossEdge T p
  · simp only [crossing_price _ _ h e]
  simp only [noncrossing _ _ h e,coupling,ite_eq_right e]
  split <;> ring

theorem square_total (g : GaugeGroup) (l : ℕ+) (T : ℕ) :
    Squares (fun U V : Configuration g l => ∑ p : Face l, coupling T p U V) :=
  Squares.sum _ _ (coupling_square g T)

theorem glue_double (h : l.val = 2*T) :
    2*gluePrice T U V = gluePrice T U U + gluePrice T V V := by
  have s := (square_total g l T).symmetric U V
  have k : wilsonEnergy (paste T U V) = wilsonEnergy (paste T V U) :=
    (flip_energy _).symm.trans (congrArg _ (paste_flip U V h))
  rw [← glue_balance U V h,two_mul]
  unfold gluePrice
  rw [k,s]

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.acrossEdge
#print axioms WilsonPublicCheck.Creutz.pin
#print axioms WilsonPublicCheck.Creutz.coupling
#print axioms WilsonPublicCheck.Creutz.coupling_square
#print axioms WilsonPublicCheck.Creutz.spatial_pair
#print axioms WilsonPublicCheck.Creutz.crossing_price
#print axioms WilsonPublicCheck.Creutz.same_side
#print axioms WilsonPublicCheck.Creutz.noncrossing
#print axioms WilsonPublicCheck.Creutz.gluePrice
#print axioms WilsonPublicCheck.Creutz.glue_balance
#print axioms WilsonPublicCheck.Creutz.square_total
#print axioms WilsonPublicCheck.Creutz.glue_double
