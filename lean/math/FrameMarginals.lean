import math.FrameProducts
import math.Entanglement

/-!
# Marginals and purification in frame probabilities

A partial trace computes the sum over the outcomes of an arbitrary
complete frame in the other factor. Conditional probabilities again
form a law. Every law occurs as the marginal of an extreme joint law.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateEffects StateAutomorphisms Universal Composite
open scoped ComplexOrder Kronecker
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "M" => Matrix ι ι ℂ
local notation "N" => Matrix κ κ ℂ
local notation "J" => Matrix (ι × κ) (ι × κ) ℂ

def left (p : ListSpace (ι × κ)) := table ι (ptraceB (decode _ p))
def right (p : ListSpace (ι × κ)) := table κ (ptraceA (decode _ p))

variable {p : ListSpace (ι × κ)}

theorem marginal_laws (h : Law p) : Law (left p) ∧ Law (right p) := by
  obtain ⟨hx,ht⟩ := (law_coordinates h).1
  exact ⟨table_law ⟨ptraceB_posSemidef hx,(ptraceB_trace _).trans ht⟩,
    table_law ⟨ptraceA_posSemidef hx,(ptraceA_trace _).trans ht⟩⟩

/-- Neither the number of outcomes nor the vectors in the other frame
affect the marginal. The joint law may be entangled. -/
theorem left_sum (h : Law p) (v : Outcome ι) {α : Type} [Fintype α]
    (w : α → Outcome κ) (hw : ∑ i, panel (w i) = 1) :
    ∑ i, p (pair v (w i)) = left p v := by
  have hj : ∑ i, panel (pair v (w i)) = panel v ⊗ₖ (1 : N) := by
    simp only [panel_pair]
    rw [← hw]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]
  obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp h
  rw [left,decode_table hx.1.isHermitian,table_sum,hj,table_apply]
  exact congrArg Complex.re (reduced_state_alice _ _)

theorem right_sum (h : Law p) (w : Outcome κ) {α : Type} [Fintype α]
    (v : α → Outcome ι) (hv : ∑ i, panel (v i) = 1) :
    ∑ i, p (pair (v i) w) = right p w := by
  have hj : ∑ i, panel (pair (v i) w) = (1 : M) ⊗ₖ panel w := by
    simp only [panel_pair,← Composite.sum_kronecker,hv]
  obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp h
  rw [right,decode_table hx.1.isHermitian,table_sum,hj,table_apply]
  exact congrArg Complex.re (reduced_state _ _)

theorem conditional_right (h : Law p) {v : Outcome ι} (hv : 0 < left p v) :
    Law (fun w => p (pair v w) / left p v) where
  nonneg w := div_nonneg (h.nonneg _) hv.le
  normalized α _ w hw := by
    rw [← Finset.sum_div,left_sum h v w hw,div_self hv.ne']

theorem conditional_left (h : Law p) {w : Outcome κ} (hw : 0 < right p w) :
    Law (fun v => p (pair v w) / right p w) where
  nonneg v := div_nonneg (h.nonneg _) hw.le
  normalized α _ v hv := by
    rw [← Finset.sum_div,right_sum h w v hv,div_self hw.ne']

/-- Purity here means extremality in the convex set of joint probability
lists. There is no prior specification of a state vector. -/
theorem purify {p : ListSpace ι} (hp : Law p) :
    ∃ q ∈ (laws (ι × ι)).extremePoints ℝ, left q = p := by
  obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
  obtain ⟨v,hv,he⟩ := Entanglement.purification hx.1 hx.2
  refine ⟨_,(pure _).mpr ⟨v,hv,rfl⟩,?_⟩
  rw [left,decode_table (ketbra_posSemidef _).isHermitian,he]

end
end Theory.FrameTheory
