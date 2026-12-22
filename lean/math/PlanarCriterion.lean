import math.PlanarVolume

/-!
# A reduction of the Wilson expansion target to ordinary moments

Use the full finite-volume moment table of each probe tuple. Conditional
on the two limits and the even expansions for ordinary moments, U28 is
equivalent to one leading order bound at each arity and three tests on
arbitrarily large ranks. There are no unknown coefficients in the tests.
-/
namespace Theory.PlanarRates
noncomputable section
set_option autoImplicit false
open UnsolvedTargets Infrared Filter Topology

variable {M : Type*} {Probe : ℕ → Type*}

abbrev Lattice (Probe : ℕ → Type*) :=
  ∀ k, Probe k → Finset (Fin k) → ℕ → Table

abbrev Continuum (Probe : ℕ → Type*) :=
  ∀ k, Probe k → Finset (Fin k) → Series

def full (W : M → Lattice Probe) (m : M) (k : ℕ) (p : Probe k) (N : ℕ) :=
  finiteJoint (fun b => W m k p b N)

def jointLimit (m : Continuum Probe) (k : ℕ) (p : Probe k) := cumulant (m k p)

def ordinary (w : Lattice Probe) (m : Continuum Probe) : Prop :=
  ∀ k, 0 < k → ∀ p, ∀ b : Finset (Fin k), b.Nonempty →
    (∀ N, 2 ≤ N → infiniteBox (w k p b N) (m k p b N)) ∧ expandable (m k p b)

def estimates (m : Continuum Probe) :=
  (∀ k, 0 < k → ∀ p, bounded (scale (k-1) (jointLimit m k p))) ∧ readings (jointLimit m)

variable {W : M → Lattice Probe} {m : M} {q : Continuum Probe}

theorem moments (a : ordinary (W m) q) (k : ℕ) (r : 0 < k) (p : Probe k)
    (N : ℕ) (n : 2 ≤ N) : infiniteBox (full W m k p N) (jointLimit q k p N) :=
  box_joint (fun b => W m k p b N) (fun b => q k p b N) (fun b e => (a k r p b e).1 N n)

theorem sufficient (a : ordinary (W m) q) (b : estimates q) :
    planarWilsonExpansion (full W) := by
  have h (k : ℕ) (p : Probe k) : ∃ c, 0 < k →
      evenExpansion (scale (k-1) (jointLimit q k p)) c := by
    by_cases r : 0 < k
    · obtain ⟨c,v⟩ := (connected_iff (k-1) (m := q k p)
        (fun i e => (a k r p i e).2)).mpr (b.1 k r p)
      exact ⟨c,fun _ => v⟩
    exact ⟨0,fun e => (r e).elim⟩
  choose c h using h
  exact ⟨m,jointLimit q,c,fun k r p => ⟨moments a k r p,h k p r⟩,
    (tests (f := jointLimit q) (c := c) (fun k r p => h k p r)).mp b.2⟩

theorem criterion (Q : M → Continuum Probe) (a : ∀ i, ordinary (W i) (Q i)) :
    planarWilsonExpansion (full W) ↔ ∃ i, estimates (Q i) := by
  constructor
  · rintro ⟨i,f,c,h,e⟩
    have v (k : ℕ) (r : 0 < k) (p : Probe k) :
        evenExpansion (scale (k-1) (jointLimit (Q i) k p)) (c k p) := by
      refine PlanarRates.congr ?_ (h k r p).2
      filter_upwards [eventually_ge_atTop 2] with N n
      rw [scale,box_unique ((h k r p).1 N n) (moments (a i) k r p N n)]
    exact ⟨i,fun k r p => of_limit (leading (v k r p)),(tests v).mpr e⟩
  rintro ⟨i,b⟩
  exact sufficient (a i) b

end
end Theory.PlanarRates
