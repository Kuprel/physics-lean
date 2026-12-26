import math.CoupledDynamics

/-!
# From local probability clocks to a global parameter

A chart is one experiment with a chosen preparation and locally monotone
response. Shared event identifiers specify the overlaps. The index types
carry no order, topology or time. All charts use the same transverse
frame, orientation and kinetic normalization.
-/

namespace Theory.JacobiEvolution.Coupled
noncomputable section
open Set
open scoped Matrix.Norms.Operator

structure Atlas (m : ℕ) (E I : Type*) where
  region : I → Set E
  axis : I → Fin m
  observe : ∀ i, region i → Report m

namespace Atlas
variable {m : ℕ} {E I : Type*} (L : Atlas m E I)

def clock (i : I) := time (L.axis i) (L.observe i)
def localForce (i : I) := force (L.axis i) (L.observe i)

/-- Finite routes are built from within-experiment comparisons.
The third index records the sum of the measured differences. -/
inductive Route : E → E → ℝ → Prop where
  | stay (a : E) : Route a a 0
  | step (i : I) (a b : L.region i) : Route a.val b.val (L.clock i b - L.clock i a)
  | join {a b c : E} {s t : ℝ} : Route a b s → Route b c t → Route a c (s+t)

variable {L} {a b c o : E} {s t : ℝ}

theorem Route.reverse (d : L.Route a b t) : L.Route b a (-t) := by
  induction d with
  | stay x => simpa using Route.stay (L := L) x
  | step i x y => simpa using Route.step (L := L) i y x
  | join _ _ left right => simpa [add_comm] using right.join left

variable (L)
def Connected (o : E) := ∀ e, ∃ t, L.Route o e t
def Closed (o : E) := ∀ t, L.Route o o t → t = 0

def Agrees (T : E → ℝ) :=
  ∀ i (x y : L.region i), T y.val - T x.val = L.clock i y - L.clock i x

def integrate (o e : E) : ℝ := by
  classical
  exact if h : ∃ t, L.Route o e t then h.choose else 0

variable {L} {T : E → ℝ}

theorem Agrees.along (h : L.Agrees T) (d : L.Route a b t) : T b - T a = t := by
  induction d with
  | stay x => exact sub_self _
  | step i x y => exact h i x y
  | join _ _ left right => rw [← left,← right]; ring

theorem Agrees.closed (h : L.Agrees T) (o : E) : L.Closed o := by
  intro t d
  rw [← h.along d,sub_self]

theorem integrate_eq (d : L.Route o a t) (z : L.Closed o) : L.integrate o a = t := by
  have ex : ∃ s, L.Route o a s := ⟨t,d⟩
  rw [integrate,dite_eq_left ex]
  have h := z _ (ex.choose_spec.join d.reverse)
  linarith

theorem base (z : L.Closed o) : L.integrate o o = 0 :=
  integrate_eq (Route.stay o) z

theorem agrees (c : L.Connected o) (z : L.Closed o) : L.Agrees (L.integrate o) := by
  intro i x y
  obtain ⟨s,d⟩ := c x.val
  rw [integrate_eq (d.join (Route.step i x y)) z,integrate_eq d z]
  ring

theorem Agrees.unique (h : L.Agrees T) (c : L.Connected o) (zero : T o = 0) :
    T = L.integrate o := by
  funext e
  obtain ⟨t,d⟩ := c e
  rw [integrate_eq d (h.closed o),← h.along d,zero,sub_zero]

theorem loop_iff (c : L.Connected o) :
    L.Closed o ↔ ∃! T : E → ℝ, T o = 0 ∧ L.Agrees T := by
  constructor
  · intro z
    exact ⟨L.integrate o,⟨base z,agrees c z⟩,fun _ h => h.2.unique c h.1⟩
  · rintro ⟨_,⟨_,h⟩,_⟩
    exact h.closed o

def shift (F : Tidal m) (u : ℝ) : Tidal m where
  K t := F.K (t+u)
  cont := F.cont.comp (continuous_id.add continuous_const)
  symm _ := F.symm _

variable [NeZero m]

/-- One global law, with the origins of the local experiments free. -/
def Realizes (L : Atlas m E I) (F : Tidal m) (T : E → ℝ) :=
  ∀ i, ∃ b : ℝ, Describes (L.axis i) (L.observe i) (shift F b)
    (fun e : L.region i => T e.val - b)

/-- Test only quantities calculated from the reports. Distinct events
with equal integrated time must agree on the inferred force. -/
def Consistent (L : Atlas m E I) (o : E) :=
  L.Closed o ∧ (∀ i, Test (L.axis i) (L.observe i)) ∧
  ∃ k : ℝ → Screen m, Continuous k ∧ (∀ t, (k t).IsSymm) ∧
    ∀ i (e : L.region i), k (L.integrate o e.val) = L.localForce i (L.clock i e)

variable {F G : Tidal m}

theorem Realizes.agrees (h : L.Realizes F T) : L.Agrees T := by
  intro i x y
  obtain ⟨b,d⟩ := h i
  rw [clock,d.elapsed]
  ring

theorem Realizes.force_eq (h : L.Realizes F T) (i : I) (e : L.region i) :
    F.K (T e.val) = L.localForce i (L.clock i e) := by
  obtain ⟨b,d⟩ := h i
  rw [localForce,clock,d.elapsed,d.recovery (mem_range_self e)]
  change _ = F.K (T e.val - b + b)
  rw [sub_add_cancel]

theorem Realizes.consistent (h : L.Realizes F T) (c : L.Connected o) (zero : T o = 0) :
    L.Consistent o := by
  refine ⟨h.agrees.closed o,?_,F.K,F.cont,F.symm,?_⟩
  · intro i
    obtain ⟨_,d⟩ := h i
    exact d.test
  · rw [← h.agrees.unique c zero]
    exact h.force_eq

theorem Consistent.realized (d : L.Consistent o) (c : L.Connected o) :
    ∃ F, L.Realizes F (L.integrate o) := by
  obtain ⟨z,tests,k,con,sym,fit⟩ := d
  let F : Tidal m := ⟨k,con,sym⟩
  refine ⟨F,?_⟩
  intro i
  obtain ⟨a,ha⟩ := (tests i).launch
  let b := L.integrate o a.val
  have off (e : L.region i) : L.integrate o e.val - b = L.clock i e := by
    rw [show b = L.integrate o a.val from rfl,agrees c z i a e,
      show L.clock i a = 0 from ha,sub_zero]
  refine ⟨b,?_⟩
  rw [show (fun e : L.region i => L.integrate o e.val - b) = L.clock i from funext off]
  apply (tests i).realize
  rintro _ ⟨e,rfl⟩
  change k (L.clock i e + b) = L.localForce i (L.clock i e)
  rw [show L.clock i e + b = L.integrate o e.val by rw [← off e,sub_add_cancel]]
  exact fit i e

/-- Global clock and one force history, determined at all measured
events even when extensions beyond the observed times differ. -/
theorem atlas_iff (c : L.Connected o) :
    L.Consistent o ↔ ∃! T : E → ℝ, T o = 0 ∧ ∃ F, L.Realizes F T := by
  constructor
  · intro d
    refine ⟨L.integrate o,⟨base d.1,d.realized c⟩,?_⟩
    rintro _ ⟨z,_,h⟩
    exact h.agrees.unique c z
  · rintro ⟨_,⟨z,_,h⟩,_⟩
    exact h.consistent c z

end Atlas
end
end Theory.JacobiEvolution.Coupled
