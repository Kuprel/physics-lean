import math.OmissionExamples
import math.BitTestLimits

/-!
# Uniform approximation and exact binary readings

Use a segment between two point preparations and the same fair binary
readout throughout. The available effects can distinguish exact from
approximate discrimination, or distinguish a test from its reflection.
-/
namespace Theory.TestAvailability
open Set ModelOperations OperationalProperties OmissionExamples
noncomputable section

/-- Arbitrarily small reductions of the gain give a uniform
approximation on the entire state set, even if it is unbounded. -/
theorem approximation_of_dimming {V : Type*} [AddCommGroup V] [Module ℝ V]
    (O : Operations V)
    (dim : ∀ e : Module.Dual ℝ V, MapsTo e O.states (Icc 0 1) →
      ∀ d : ℝ, d ∈ Ioo 0 1 → (1-d) • e ∈ O.effects) : Approximation O := by
  intro e he ε hε
  let d := min (ε/2) (1/2)
  have pos : 0 < d := lt_min (by linarith) (by norm_num)
  have small : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have bd : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨_,dim e he d ⟨pos,bd⟩,fun v hv => ?_⟩
  obtain ⟨lo,hi⟩ := he hv
  change |(1-d) * e v - e v| < ε
  rw [show (1-d) * e v - e v = -(d * e v) by ring,abs_neg,
    abs_of_nonneg (mul_nonneg pos.le lo)]
  exact (mul_le_of_le_one_right pos.le hi).trans_lt small

def K := segment ℝ x y
def total : Module.Dual ℝ Space := first +
  (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
def coin : Space →ₗ[ℝ] Matrix Bool Bool ℂ :=
  total.smulRight ((1/2 : ℂ) • (1 : Matrix Bool Bool ℂ))

theorem includes : two ⊆ K := by
  rintro _ (rfl|rfl)
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _

theorem left : x ∈ K := includes (by simp [two])
theorem right : y ∈ K := includes (by simp [two])

theorem weight {v : Space} (hv : v ∈ K) : total v = 1 := by
  obtain ⟨a,b,_,_,h,rfl⟩ := hv
  simpa [total,first,x,y] using h

theorem fair {v : Space} (hv : v ∈ K) (i : Bool) : (coin v i i).re = 1/2 := by
  simp [coin,weight hv]

theorem first_valid : MapsTo first K (Icc 0 1) :=
  ((convex_Icc (0:ℝ) 1).linear_preimage first).segment_subset
    (by norm_num [first,x]) (by norm_num [first,y])

theorem exchange_image : ⇑exchange '' K = K := by
  change exchange.toAffineMap '' segment ℝ x y = _
  rw [image_segment]
  exact segment_symm ℝ y x

def restricted (allow : Module.Dual ℝ Space → Prop) (move : Bool) : Operations Space where
  states := K
  changes := (lab K true move).changes
  effects := {f | MapsTo f K (Icc 0 1) ∧ allow f}
  valid _ h := h.1
  onto := (lab K true move).onto

/-- All exact discriminators remain, but exchanging two labels can
move a test out of the available set. -/
def asymmetric := restricted (fun f =>
  f x < 1 ∨ (∀ v ∈ K, f v = 1) ∨ ∃ v ∈ K, f v = 0) true

/-- The only attainable test taking value one anywhere is certainty. -/
def unsharp := restricted (fun f =>
  (∀ v ∈ K, f v < 1) ∨ ∀ v ∈ K, f v = 1) false

theorem dense {allow : Module.Dual ℝ Space → Prop} {move : Bool}
    (all : ∀ f, (∀ v ∈ K, f v < 1) → allow f) :
    Approximation (restricted allow move) := by
  apply approximation_of_dimming
  intro e he d hd
  have h (v) (hv : v ∈ K) : (1-d) * e v ∈ Ico (0:ℝ) 1 := by
    obtain ⟨lo,hi⟩ := he hv
    have pos := (sub_pos.mpr hd.2).le
    exact ⟨mul_nonneg pos lo,(mul_le_of_le_one_right pos hi).trans_lt (sub_lt_self _ hd.1)⟩
  exact ⟨fun v hv => ⟨(h v hv).1,(h v hv).2.le⟩,all _ fun v hv => (h v hv).2⟩

theorem asymmetric_complete : Approximation asymmetric ∧ Attainment asymmetric :=
  ⟨dense (fun _ h => .inl (h x left)),BitTestLimits.attainment _
    (fun e he a ha _ _ h0 h1 => ⟨e,⟨he,.inr (.inr ⟨a,ha,h0⟩)⟩,h0,h1⟩)⟩

theorem unsharp_dense : Approximation unsharp := dense fun _ h => .inl h

/-- The reflected rule takes value 1 at x and is everywhere at least
one half. It meets none of the three availability criteria. -/
theorem missing_reflection : ∃ f ∈ asymmetric.effects, f.comp exchange ∉ asymmetric.effects := by
  let f := total - (1/2:ℝ) • first
  have value (v) (hv : v ∈ K) : f v = 1 - (1/2) * first v := by simp [f,weight hv]
  have bounds (v) (hv : v ∈ K) : f v ∈ Icc (1/2:ℝ) 1 := by
    rw [value v hv]
    obtain ⟨lo,hi⟩ := first_valid hv
    constructor <;> linarith
  have hx : f x = 1/2 := by rw [value x left]; norm_num [first,x]
  have hy : f y = 1 := by rw [value y right]; norm_num [first,y]
  refine ⟨f,⟨fun v hv => ⟨by linarith [(bounds v hv).1],(bounds v hv).2⟩,
    .inl (by linarith)⟩,?_⟩
  intro h
  rcases h.2 with h|h|⟨v,hv,h⟩
  · exact hy.not_lt h
  · have eq : f x = 1 := h y right
    linarith
  · have mem : exchange v ∈ K := exchange_image.subset (mem_image_of_mem _ hv)
    change f (exchange v) = 0 at h
    linarith [(bounds _ mem).1]

end
end Theory.TestAvailability
