import math.CPTJost

/-! # Distributional boundary values of the analytic CPT identity -/
namespace Theory.CPT
open Complex Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

variable {n : ℕ} {A : Type*}

abbrev Test := {f : Point → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}
abbrev Letter (A : Type*) := A × Test
abbrev Word (A : Type*) := List (Letter A)

def reflect (p : Letter A) : Letter A :=
  (p.1,⟨fun x => p.2.val (-x),p.2.property.1.comp contDiff_neg,
    p.2.property.2.comp_homeomorph (Homeomorph.neg _)⟩)

def reflected (w : Word A) := (w.map reflect).reverse

/-- Symmetrically spaced imaginary times. The imaginary time differences
are negative in the order used for the vacuum distributions. -/
def offset (i : Fin n) := (i.val:ℝ) - i.rev.val
def regularize (ε : ℝ) (x : RealPoints n) : Points n := fun i j =>
  (x i j : ℂ) + (if j = 0 then ((ε*offset i:ℝ) : ℂ)*I else 0)

theorem interchange (ε : ℝ) (x : RealPoints n) :
    regularize ε (-rev x) = invert (regularize ε x) := by
  funext i j
  simp only [regularize,Pi.neg_apply,rev,invert,offset,Fin.rev_rev,Complex.ofReal_neg]
  split <;> push_cast <;> ring

theorem substitute (f : RealPoints n → ℂ) :
    (∫ x : RealPoints n, f (-rev x)) = ∫ x, f x := by
  let r : RealPoints n ≃ᵐ RealPoints n :=
    MeasurableEquiv.arrowCongr' Fin.revPerm (MeasurableEquiv.refl Point)
  have h : MeasurePreserving r :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  exact (h.integral_comp' (fun y => f (-y))).trans (integral_neg_eq_self f volume)

def test (w : Fin n → Letter A) (x : RealPoints n) :=
  ∏ i, ((w i).2.val (x i) : ℂ)
def reflectedSlots (w : Fin n → Letter A) (i : Fin n) := reflect (w i.rev)
def label (w : Fin n → Letter A) (i : Fin n) := (w i).1

theorem reflect_word (w : Fin n → Letter A) :
    List.ofFn (reflectedSlots w) = reflected (List.ofFn w) := by
  rw [reflected,List.map_ofFn,← rev_list]
  rfl

theorem test_reflect (w : Fin n → Letter A) (x : RealPoints n) :
    test (reflectedSlots w) (-rev x) = test w x := by
  simp only [test,reflectedSlots,reflect,Pi.neg_apply,rev,neg_neg]
  exact Equiv.prod_comp Fin.revPerm (fun i => ((w i).2.val (x i) : ℂ))

def smear (K : Kernel A) (w : Fin n → Letter A) (ε : ℝ) :=
  ∫ x : RealPoints n, test w x * W K (label w) (regularize ε x)

def wordPhase (s : A → Spin) (w : Word A) := phase s (w.map Prod.fst)

/-- The vacuum distributions are the ordered tube boundary values on
real compactly supported smooth test functions. -/
structure Boundary (s : A → Spin) (K : Kernel A) (M : Word A → ℂ)
    extends Continuation s K where
  tube : ∀ {n} (x : RealPoints n) {ε : ℝ}, 0 < ε → regularize ε x ∈ U n
  limit : ∀ {n} (w : Fin n → Letter A),
    Tendsto (smear K w) (𝓝[>] 0) (𝓝 (M (List.ofFn w)))

namespace Boundary
variable {s : A → Spin} {K : Kernel A} {M : Word A → ℂ}
  (B : Boundary s K M)
include B

theorem at_depth (w : Fin n → Letter A) {ε : ℝ} (he : 0 < ε) :
    smear K (reflectedSlots w) ε = wordPhase s (List.ofFn w) * smear K w ε := by
  unfold smear
  rw [← substitute,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [test_reflect,interchange,show label (reflectedSlots w) = rev (label w) by rfl,
    B.analytic_cpt (label w) _ (B.tube x he)]
  rw [wordPhase,List.map_ofFn]
  exact mul_left_comm _ _ _

theorem cpt (w : Word A) : M (reflected w) = wordPhase s w * M w := by
  have h := B.limit (reflectedSlots w.get)
  rw [reflect_word,List.ofFn_get] at h
  have k := B.limit w.get
  rw [List.ofFn_get] at k
  apply tendsto_nhds_unique_of_eventuallyEq h (k.const_mul (wordPhase s w))
  filter_upwards [self_mem_nhdsWithin] with ε he
  simpa only [List.ofFn_get] using B.at_depth w.get (show 0 < ε from he)

end Boundary
end
end Theory.CPT
