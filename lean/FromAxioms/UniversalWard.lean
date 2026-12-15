import FromAxioms.RegulatedWard

/-!
# Four finite charge tests

Three directions in one background and one repeated direction in a
second background suffice. The two backgrounds can have arbitrary
paired levels. Their chiral indices must differ. A universal nonzero
coupling is obtained from the spin-two frame tests. This lets us
separate the gravitational and cubic sums. The two other differences
isolate the colour and weak sums.

The equivalence concerns the four hypercharge sums. Pure colour
cancellation, if needed, is an independent test.
-/
namespace FromAxioms.UniversalWard
open Charges AnomalyTraces WardTraces ChiralRegulator RegulatedWard
noncomputable section

variable {l : List Kind} {g : Kind → ℝ} {τ : ℝ}
    (G : Gravity l g) (D : Geometry (Channels l)) (B C : Background)

def hyper : Direction := ⟨0,0,0,1⟩
def colour : Direction := ⟨1,0,0,1⟩
def weak : Direction := ⟨0,0,1,1⟩

def four (l : List Kind) (g : Kind → ℝ) (τ : ℝ) (D : Geometry (Channels l))
    (B C : Background) : Prop :=
  Test l g B τ D hyper ∧ Test l g B τ D colour ∧
  Test l g B τ D weak ∧ Test l g C τ D hyper

private theorem pure_zero (l : List Kind) (a u : ℝ) : anomaly l a 0 u 0 0 = 0 := by
  have hs (k : Kind) : weights k (fun x => x^3 + 0*x) a 0 u 0 = 0 := by
    unfold weights
    split_ifs <;> ring
  unfold anomaly
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.map_cons,List.sum_cons,hs,zero_add,ih]

include G in
theorem isolate (ht : 0 < τ) (hl : Allowed l) (a u : ℝ) :
    Test l g B τ D ⟨a,0,u,1⟩ ↔
      6*a^2 * strongSum l + 6*u^2 * weakSum l +
        G.g₀^2 * ChiralRegulator.index B * gravitySum l + cubicSum l = 0 := by
  rw [test_iff _ _ _ ht]
  dsimp
  rw [universal l g G.E G.k G.angle G.positive G.energy G.transfer G.transverse G.frames,
    polynomial l hl,pure_zero]
  ring_nf

include G in
theorem four_iff (ht : 0 < τ) (hl : Allowed l)
    (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C) :
    four l g τ D B C ↔ Consistent l := by
  rw [four,hyper,colour,weak,isolate G D B ht hl,isolate G D B ht hl,
    isolate G D B ht hl,isolate G D C ht hl]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have hz : gravitySum l = 0 := by
      apply (mul_eq_zero.mp (show G.g₀^2 * (ChiralRegulator.index B -
        ChiralRegulator.index C) * gravitySum l = 0 from ?_)).resolve_left
        (mul_ne_zero (pow_ne_zero 2 G.active) (sub_ne_zero.mpr hi))
      linear_combination h₁ - h₄
    rw [hz] at h₁ h₂ h₃
    exact ⟨by linarith,by linarith,hz,by linarith⟩
  · rintro ⟨hs,hw,hg,hc⟩
    simp [hs,hw,hg,hc]

include G in
theorem all_directions (ht : 0 < τ) (hl : Allowed l)
    (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    (hc : ∀ a b u, anomaly l a b u 0 0 = 0) :
    four l g τ D B C ↔ ∀ (D' : Geometry (Channels l)) (B' : Background) (d : Direction),
      Test l g B' τ D' d := by
  constructor
  · intro h D' B' d
    rw [test_iff _ _ _ ht,universal l g G.E G.k G.angle G.positive G.energy G.transfer
      G.transverse G.frames]
    exact (cancel_iff l hl).mpr ⟨hc,(four_iff G D B C ht hl hi).mp h⟩ _ _ _ _ _
  · intro h
    exact ⟨h D B hyper,h D B colour,h D B weak,h D C hyper⟩

end
end FromAxioms.UniversalWard
