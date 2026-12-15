import FromAxioms.Charges

/-!
# From diagonal anomaly traces to electric charges

Test arbitrary traceless diagonal colour and weak generators and hypercharge.
The cubic trace and the mixed gravitational trace must vanish independently.
We compute their coefficients from the individual weights. The quantum
statement that a consistent gauge theory must pass these tests is external.
-/
namespace FromAxioms.AnomalyTraces
open Charges
noncomputable section

def weights (k : Kind) (f : ℝ → ℝ) (a b u t : ℝ) : ℝ :=
  let w := fun x => if k.partners = 2 then f (x + u) + f (x - u) else f x
  let y := t * k.Y
  (k.hand : ℝ) * if k.colours = 3 then w (y + a) + w (y + b) + w (y - a - b) else w y

def anomaly (l : List Kind) (a b u t r : ℝ) : ℝ :=
  (l.map fun k => weights k (fun x => x ^ 3 + r * x) a b u t).sum

def Allowed (l : List Kind) := ∀ k ∈ l,
    (k.colours = 1 ∨ k.colours = 3) ∧ (k.partners = 1 ∨ k.partners = 2)

def Cancel (l : List Kind) := ∀ a b u t r, anomaly l a b u t r = 0

private theorem singleton (k : Kind) (a b u t r : ℝ)
    (hc : k.colours = 1 ∨ k.colours = 3) (hw : k.partners = 1 ∨ k.partners = 2) :
    anomaly [k] a b u t r =
      anomaly [k] a b u 0 0 + 6 * t * (a^2 + a*b + b^2) * strongSum [k] +
      6 * t * u^2 * weakSum [k] + t*r * gravitySum [k] + t^3 * cubicSum [k] := by
  rcases hc with hc|hc <;> rcases hw with hw|hw <;>
    norm_num [anomaly,weights,strongSum,weakSum,gravitySum,cubicSum,hc,hw] <;> ring

theorem polynomial (l : List Kind) (hl : Allowed l) (a b u t r : ℝ) :
    anomaly l a b u t r =
      anomaly l a b u 0 0 + 6 * t * (a^2 + a*b + b^2) * strongSum l +
      6 * t * u^2 * weakSum l + t*r * gravitySum l + t^3 * cubicSum l := by
  induction l with
  | nil => simp [anomaly,strongSum,weakSum,gravitySum,cubicSum]
  | cons k l ih =>
    obtain ⟨hc,hw⟩ := hl k (by simp)
    have hs := singleton k a b u t r hc hw
    have ht := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    simp only [anomaly,strongSum,weakSum,gravitySum,cubicSum,List.map_cons,List.sum_cons,
      List.map_nil,List.sum_nil,add_zero] at hs ht ⊢
    rw [hs,ht]
    ring

/-- The pure colour contribution and the four hypercharge sums are
independently testable. Four choices suffice once pure colour cancels. -/
theorem cancel_iff (l : List Kind) (hl : Allowed l) :
    Cancel l ↔ (∀ a b u, anomaly l a b u 0 0 = 0) ∧ Consistent l := by
  constructor
  · intro h
    refine ⟨fun a b u => h a b u 0 0, ?_⟩
    have test (a u r : ℝ) := polynomial l hl a 0 u 1 r
    unfold Cancel at h
    simp only [h] at test
    unfold Consistent
    have h₁ := test 0 0 0
    have h₂ := test 1 0 0
    have h₃ := test 0 1 0
    have h₄ := test 0 0 1
    constructor
    · linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hp,hs,hw,hg,hc⟩ a b u t r
    rw [polynomial l hl, hp, hs,hw,hg,hc]
    ring

theorem family_cancel (qu qe : ℝ) :
    Cancel (family qu qe) ↔ qu = 2 / 3 ∧ qe = -1 := by
  have ha : Allowed (family qu qe) := by
    intro k hk
    simp [family] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp
  have hp (a b u : ℝ) : anomaly (family qu qe) a b u 0 0 = 0 := by
    norm_num [anomaly,family,weights]
    ring
  rw [cancel_iff _ ha, and_iff_right hp, charges_forced]

end
end FromAxioms.AnomalyTraces

