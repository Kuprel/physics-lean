import math.SoftScaling
import math.CarrierRange

/-!
# Separating range, spin and universality

A static range measurement and a collinear energy test on the same
exchange give independent information. For several candidate poles,
use the coefficient of the long-distance tail in each channel. Linear
energy response can identify the net spin-two part even if contributions
of the same spin cancel. All these conclusions are conditional on the
radial and leading soft laws stated here.
-/

namespace Theory.CarrierSelection

open HigherSpin CarrierRange SoftScaling
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A single nonzero exchange. The split test can be made on one
collision of hard null particles with nonvanishing soft factor. -/
theorem single (M : Mode) {A : ℝ} (ht : Tail M A) (ha : A ≠ 0)
    (x : Rays ι) (g : ι → ℂ) (j : ℕ)
    (hn : soft j (signed x g) x.p x.q x.e ≠ 0)
    (hs : SplitInvariant j (signed x g) x.p x.q x.e) :
    M.mass = 0 ∧ j = 2 :=
  ⟨massless ht ha, ((split_iff ..).mp hs).resolve_right hn⟩

structure Sector (ι : Type*) where
  mode : Mode
  tail : ℝ
  measured : Tail mode tail
  spin : ℕ
  weight : ι → ℂ

variable (x : Rays ι) (S : κ → Sector ι)

/-- Finite linear superposition of the coefficients seen at long range. -/
def response (r : ℝ) : ℂ :=
  ∑ k, ((S k).tail : ℂ) *
    soft (S k).spin (signed x (S k).weight) (rescale r x.p) x.q x.e

def strength (k : κ) : ℂ :=
  ((S k).tail : ℂ) * soft (S k).spin (signed x (S k).weight) x.p x.q x.e

private def spectrum : Polynomial ℂ :=
  ∑ k, Polynomial.monomial (S k).spin (strength x S k)

private theorem spectrum_eval {r : ℝ} (hr : 0 < r) :
    Polynomial.eval (r : ℂ) (spectrum x S) = (r : ℂ) * response x S r := by
  rw [spectrum,Polynomial.eval_finsetSum,response,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_monomial,mul_left_comm (r : ℂ), homogeneous _ _ _ _ _ hr, strength]
  ring

/-- In a finite mixture the complete energy law fixes the sum of the
coefficients of each spin. It does not identify the individual modes
inside a degenerate sector. -/
theorem coefficients {C : ℂ} (h : ∀ r : ℝ, 0 < r → response x S r = C*r) (j : ℕ) :
    (∑ k, if (S k).spin = j then strength x S k else 0) = if 2 = j then C else 0 := by
  have e : spectrum x S = Polynomial.monomial 2 C := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Infinite.image Complex.ofReal_injective.injOn
      (Set.Ioi_infinite (0:ℝ))).mono
    rintro _ ⟨r,hr,rfl⟩
    change Polynomial.eval (r:ℂ) _ = _
    rw [spectrum_eval x S hr, h r hr, Polynomial.eval_monomial]
    ring
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff j) e
  simpa only [spectrum, Polynomial.finsetSum_coeff,Polynomial.coeff_monomial_apply,
    @eq_comm _ j] using hc

theorem finite_selection {C : ℂ} (hc : C ≠ 0)
    (h : ∀ r : ℝ, 0 < r → response x S r = C*r) :
    ∃ k, (S k).mode.mass = 0 ∧ (S k).spin = 2 ∧ strength x S k ≠ 0 := by
  have e := coefficients x S h 2
  rw [ite_eq_left rfl] at e
  by_contra! hn
  apply hc
  rw [← e]
  refine Finset.sum_eq_zero fun k _ => ?_
  split
  · rename_i hj
    by_cases ht : (S k).tail = 0
    · simp [strength,ht]
    exact hn k (massless (S k).measured ht) hj
  · rfl

section Coupling

variable {L : Type*} (meet : L → L → Prop) (g : L → ℂ)

/-- On each observed edge there is a nonsingular deflecting collision
for which the polarization shift leaves the soft factor unchanged. -/
def Passes (j : ℕ) : Prop :=
  ∀ a b, meet a b → ∃ E F k θ : ℝ, 0 < E ∧ 0 < F ∧ k ≠ 0 ∧ Real.sin θ ≠ 0 ∧
    Invariant j (weights (g a) (g b)) (momenta E F k θ) qUp pol

theorem spin_two_passes :
    Passes meet g 2 ↔ ∀ a b, meet a b → g a = g b := by
  constructor
  · intro h a b hab
    obtain ⟨E,F,k,θ,hE,hF,hk,hθ,ht⟩ := h a b hab
    exact (spin_two_equivalence_principle E F k θ _ _ hE hF hk hθ).mp ht
  · intro h a b hab
    have he : (0:ℝ) < 2 := by norm_num
    have ht : Real.sin (Real.pi / 2) ≠ 0 := by simp
    exact ⟨2,2,1,_,he,he,one_ne_zero,ht,
      (spin_two_equivalence_principle _ _ _ _ _ _ he he one_ne_zero ht).mpr (h a b hab)⟩

theorem connected (hc : ∀ a b, Relation.EqvGen meet a b) :
    Passes meet g 2 ↔ ∀ a b, g a = g b := by
  rw [spin_two_passes]
  refine ⟨fun h a b => ?_, fun h a b _ => h a b⟩
  have eq (i j : L) (hij : Relation.EqvGen meet i j) : g i = g j := by
    induction hij with
    | rel i j e => exact h i j e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ e f => exact e.trans f
  exact eq a b (hc a b)

/-- Counterexamples to inferring the spin from equal nonzero
couplings, an inverse-distance tail and the elastic frame tests alone.
The scalar and vector pass these tests even for unequal couplings. -/
theorem lower_spins : Passes meet g 0 ∧ Passes meet g 1 := by
  have he : (0:ℝ) < 2 := by norm_num
  have ht : Real.sin (Real.pi / 2) ≠ 0 := by simp
  exact ⟨fun _ _ _ => ⟨2,2,1,_,he,he,one_ne_zero,ht,spin_zero_no_condition _ _ _ _⟩,
    fun _ _ _ => ⟨2,2,1,_,he,he,one_ne_zero,ht,spin_one_no_constraint_here _ _ _ _ _ _⟩⟩

theorem universal_examples (meet : L → L → Prop) :
    Tail inverseDistance 1 ∧ ∀ j : ℕ, j ≤ 2 → Passes meet (fun _ => 1) j := by
  refine ⟨inverse_tail, fun j hj => ?_⟩
  interval_cases j
  · exact (lower_spins ..).1
  · exact (lower_spins ..).2
  · exact (spin_two_passes ..).mpr fun _ _ _ => rfl

/-- First determine the carrier, then propagate the coupling equality.
A nonzero soft response supplies the required nonzero source. -/
theorem universal (M : Mode) {A : ℝ} (ht : Tail M A) (ha : A ≠ 0)
    (j : ℕ) (species : ι → L)
    (hn : soft j (signed x (g ∘ species)) x.p x.q x.e ≠ 0)
    (hs : SplitInvariant j (signed x (g ∘ species)) x.p x.q x.e)
    (hc : ∀ a b, Relation.EqvGen meet a b) (hw : Passes meet g j) :
    M.mass = 0 ∧ j = 2 ∧ ∃ G : ℂ, G ≠ 0 ∧ ∀ a, g a = G := by
  obtain ⟨hm,hj⟩ := single M ht ha x (g ∘ species) j hn hs
  subst j
  have he := (connected meet g hc).mp hw
  have src : ∃ a, g a ≠ 0 := by
    by_contra! h
    exact hn (by simp [soft,signed,h])
  obtain ⟨a,h⟩ := src
  exact ⟨hm,rfl,g a,h,fun b => he b a⟩

end Coupling

/-- A second route uses one fixed-angle experiment with the same
coupling on all four legs. The frame test excludes spins above two.
For the lower spins the four soft contributions cancel exactly. -/
theorem right_angle_iff {g : ℂ} (hg : g ≠ 0) (j : ℕ) :
    (Invariant j (signed rightAngle (fun _ => g)) rightAngle.p rightAngle.q rightAngle.e ∧
      soft j (signed rightAngle (fun _ => g)) rightAngle.p rightAngle.q rightAngle.e ≠ 0) ↔
        j = 2 := by
  have hp : rightAngle.p = momenta 1 1 1 (Real.pi / 2) := by
    funext i k
    fin_cases i <;> fin_cases k <;> simp [rightAngle,momenta,pA,pB,pA',pB']
  have hw : signed rightAngle (fun _ => g) = weights g g := by
    funext i
    fin_cases i <;> rfl
  have ht : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hframe : Invariant j (signed rightAngle (fun _ => g)) rightAngle.p
      rightAngle.q rightAngle.e ↔ Invariant j (weights g g) (momenta 1 1 1 (Real.pi/2))
        qUp pol := by rw [hp,hw]; rfl
  rw [hframe]
  constructor
  · rintro ⟨h,hn⟩
    have low : ¬(j = 0 ∨ j = 1) := fun l => hn (silent j l g)
    have high : ¬3 ≤ j := fun k => hg
      (((no_force_of_spin_three_or_more 1 1 1 _ g g zero_lt_one zero_lt_one
        one_ne_zero ht j k).mp h).1)
    omega
  · rintro rfl
    rw [signal,spin_two_equivalence_principle _ _ _ _ _ _ zero_lt_one zero_lt_one one_ne_zero ht]
    exact ⟨rfl,mul_ne_zero (by norm_num) hg⟩

end
end Theory.CarrierSelection
