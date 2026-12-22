import math.MovingChains

/-!
# A nonzero connected distribution with four independent positions

The first field is reflected and the three others form a packet.
Subtract all three pair contractions before testing the spatial
translations and the relative real time jointly. Compact product tests
detect a nonzero continuous time amplitude at zero displacement.
-/
namespace Theory.ConnectedSpace
open Filter Topology MeasureTheory
open FiniteIdentity (Distribution)
open ChainFields (sources)

open FieldProducts (Packet)

open SmoothExcitation (source)

open MovingChains (pack shiftedFields)
open scoped ContDiff InnerProductSpace
noncomputable section

abbrev Index := Fin 4
abbrev Space := Index → ℝ
abbrev Time := Unit → ℝ
abbrev Test := MixedTesting.Test Index Unit
abbrev Probe := FiniteEdge.Test Unit

theorem detect {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] {F : X → ℂ} (c : Continuous F)
    (h : ∀ g : X → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, g x • F x = 0) :
    F 0 = 0 := by
  have a := ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable h
  have k : F = fun _ => (0:ℂ) := (c.ae_eq_iff_eq volume continuous_const).mp a
  exact congrFun k 0

theorem product (p : Probe) (k : HasCompactSupport (fun y => p y))
    (g : Space → ℝ) (c : ContDiff ℝ ∞ g) (a : HasCompactSupport g) :
    ∃ q : Test, ∀ x, SchwartzSlice.slice x q = g x • p := by
  let f := fun z : Space × Time => g z.1 • p z.2
  have u : ContDiff ℝ ∞ f := (c.comp contDiff_fst).smul ((p.smooth ⊤).comp contDiff_snd)
  have b : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (a.isCompact.prod k.isCompact)
    intro z hz
    change g z.1 • p z.2 ≠ 0 at hz
    exact ⟨subset_tsupport g (left_ne_zero_of_smul hz),
      subset_tsupport (fun y => p y) (right_ne_zero_of_smul hz)⟩
  refine ⟨b.toSchwartzMap u,fun x => ?_⟩
  ext y
  rw [SchwartzSlice.apply]
  rfl

theorem faithful (F : Space → Distribution Unit)
    (c : ∀ p, Continuous (fun x => F x p))
    (h : ∀ q : Test, (∫ x, F x (SchwartzSlice.slice x q)) = 0)
    (p : Probe) (k : HasCompactSupport (fun y => p y)) : F 0 p = 0 := by
  refine detect (c p) (fun g u v => ?_)
  obtain ⟨q,b⟩ := product p k g u v
  have e := h q
  simp_rw [b,ContinuousLinearMap.map_smul_of_tower] at e
  exact e

variable {t d : ℝ} (hd : 0 < d)

abbrev Inputs (d : ℝ) := Index → sources d

theorem equal_packet {m : Packet} {n : ℕ} (a : m.length = n)
    (b : ∀ i, m.f i = source) : m = ConnectedBoundary.packet n := by
  subst n
  cases m with
  | mk n f h =>
    have e : f = fun _ => source := funext b
    subst f
    rfl

variable {hd} (f : sources d) (hf : f.val = source)
include hf in
theorem packed (l : List Index) :
    (pack (fun _ => f) l).val = ConnectedBoundary.packet l.length := by
  induction l with
  | nil => exact equal_packet rfl (fun i => Fin.elim0 i)
  | cons i l ih =>
    change PacketJoin.append (ChainFields.single f) (pack (fun _ => f) l).val = _
    rw [ih]
    refine equal_packet (show 1+l.length = l.length+1 from Nat.add_comm _ _) ?_
    intro j
    change Fin (1+l.length) at j
    change Fin.append (fun _ : Fin 1 => f.val) (fun _ : Fin l.length => source) j = _
    induction j using Fin.addCases with
    | left k => rw [Fin.append_left,hf]
    | right k => rw [Fin.append_right]

end
end Theory.ConnectedSpace
