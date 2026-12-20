import math.EventGateClock

/-!
# Unordered collections of probability tables

Only the distinct tables at one receiver are inputs. Finite sets of
spurious tables and arbitrary omissions leaving infinitely many
distinct genuine records do not affect the cofinite limits.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Set Filter Topology Orbital Matrix JacobiEvolution.Coupled

abbrev Tables := Set Snapshot

def read (L : Tables) (f : Snapshot → ℝ) := limUnder (cofinite ⊓ 𝓟 L) f

structure Collected (L : Tables) (p : ℕ → Snapshot) : Prop where
  many : L.Infinite
  few : (L \ range p).Finite

namespace Collected
variable {L : Tables} {p : ℕ → Snapshot} (h : Collected L p)
include h

theorem discard {K : Tables} (v : K.Infinite) (f : (K \ L).Finite) : Collected K p :=
  ⟨v,(f.union h.few).subset (by
    intro x m
    by_cases a : x ∈ L
    · exact .inr ⟨a,m.2⟩
    · exact .inl ⟨m.1,a⟩)⟩

theorem transfer {P : Snapshot → Prop} (a : ∀ᶠ n in atTop, P (p n)) :
    ∀ᶠ t in cofinite ⊓ 𝓟 L, P t := by
  rw [← Nat.cofinite_eq_atTop,eventually_cofinite] at a
  have k := (h.few.union (a.image p)).eventually_cofinite_notMem
  rw [eventually_inf_principal]
  filter_upwards [k] with t w b
  by_contra g
  rcases em (t ∈ range p) with ⟨n,rfl⟩|q
  · exact w (.inr ⟨n,g,rfl⟩)
  · exact w (.inl ⟨b,q⟩)

theorem limit {f : Snapshot → ℝ} {x : ℝ} (k : Tendsto (fun n => f (p n)) atTop (𝓝 x)) :
    read L f = x := by
  have : (cofinite ⊓ 𝓟 L).NeBot := h.many.cofinite_inf_principal_neBot
  exact (show Tendsto f (cofinite ⊓ 𝓟 L) (𝓝 x) from
    fun s b => h.transfer (P:=fun t => f t ∈ s) (k b)).limUnder_eq

theorem constant {f : Snapshot → ℝ} {x : ℝ} (k : ∀ᶠ n in atTop, f (p n) = x) :
    read L f = x := h.limit (tendsto_const_nhds.congr' (k.mono fun _ b => b.symm))

end Collected

namespace Spacing
variable {u : ℕ → ℝ} {c : ℝ} (h : Spacing u c) {S : Site} {Q : Mat}
  (o : Q*Qᵀ = 1) {L : Tables} (m : Collected L (gates S Q u))
include h o m

theorem untimed :
    read L Solver.elapsed = c ∧ read L slope = S.a ∧
      read L upright = S.vertical ∧ read L intercept = S.q ∧
      ∀ᶠ p in cofinite ⊓ 𝓟 L, Full.Good p ∧
        ∃ n, Solver.elapsed p = u n ∧ Seen p S (u n) := by
  have z := h.decode S o
  refine ⟨m.limit (h.2.2.congr' (z.mono fun _ g => g.2.1.symm)),
    m.constant (z.mono fun _ g => g.2.2.1),
    m.constant (z.mono fun _ g => g.2.2.2.1),
    m.constant (z.mono fun _ g => g.2.2.2.2),m.transfer ?_⟩
  exact z.mono fun n b => ⟨b.1,n,b.2.1,Q,o,rfl⟩

end Spacing
end
end Theory.EventGeometry.Spherical.Optics
