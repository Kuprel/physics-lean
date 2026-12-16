import FromAxioms.RicciTraces

/-!
# Contractions with one alternating tensor

Three or more alternating slots on one Riemann tensor vanish by
Bianchi. In a two-plus-two split each alternated pair projects to
the ordinary skew pair, up to a numerical factor. A further internal
metric trace vanishes. The cross pairing is the Pontryagin form.
Reversing either remaining pair is already among the permutations.
-/
namespace FromAxioms.OddContractions
noncomputable section
open Matrix Curvature FirstOrderAction CharacteristicForm EulerContractions CurvatureOrders
variable {A : Type*} [CommRing A]

def alt (R : Tensor A) (i j : J) : Block A :=
  Matrix.of fun a b => R a b i j - R a b j i

theorem triple {R : Tensor A} (h : Riemann R) (σ : Equiv.Perm J) (a b i j : J) :
    let S := permute R σ
    S a b i j + S a i j b + S a j b i = 0 := by
  obtain ⟨s,u,_,he⟩ := order h σ
  simp only [he,← mul_add]
  have hc (x y z : J) : R a x y z + R a y z x + R a z x y = 0 := by
    rw [h.second a y z x]
    linear_combination h.cyclic a x y z
  apply mul_eq_zero_of_right
  cases s <;> simp only [view,Matrix.of_apply]
  · exact hc b i j
  · linear_combination hc i b j
  · exact hc j b i

theorem project {R : Tensor A} (h : Riemann R) (σ : Equiv.Perm J) :
    ∃ c : A, (c = 2 ∨ c = -2 ∨ c = 1 ∨ c = -1) ∧
    ∀ i j a b, alt (permute R σ) i j a b = c * R a b i j := by
  obtain ⟨s,u,hu,he⟩ := order h σ
  cases s with
  | direct =>
    refine ⟨u*2,by rcases hu with rfl|rfl <;> simp,fun i j a b => ?_⟩
    simp only [alt,Matrix.of_apply,he,view]
    rw [h.second a b j i]
    ring
  | across =>
    refine ⟨u,by tauto,fun i j a b => ?_⟩
    simp only [alt,Matrix.of_apply,he,view]
    linear_combination -u * h.cyclic a b i j
  | twist =>
    refine ⟨-u,by rcases hu with rfl|rfl <;> simp,fun i j a b => ?_⟩
    simp only [alt,Matrix.of_apply,he,view]
    linear_combination u * h.cyclic a b i j

variable [Algebra ℝ A]

theorem internal {R : Tensor A} (h : Riemann R) {q : Block A} (hq : qᵀ = q)
    (σ : Equiv.Perm J) (i j : J) : pair q (alt (permute R σ) i j) = 0 := by
  obtain ⟨c,_,he⟩ := project h σ
  have hz := RicciTraces.skew_zero q h hq
  have ht := congrFun (congrFun hz i) j
  simp only [RicciTraces.traceTwo,Matrix.of_apply,Matrix.zero_apply] at ht
  unfold pair
  simp only [he]
  rw [← mul_zero c,← ht]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show q b a = q a b from congrFun (congrFun hq a) b,mul_left_comm]

def cross (q : Block A) (S T : Tensor A) (i j k l : J) :=
  tracePair (q * alt S i j) (q * alt T k l)

/-- The full alternating sum, with each pair already antisymmetrized. -/
def oriented (q : Block A) (S T : Tensor A) :=
  cross q S T 0 1 2 3 + cross q S T 2 3 0 1 -
    cross q S T 0 2 1 3 - cross q S T 1 3 0 2 +
    cross q S T 0 3 1 2 + cross q S T 1 2 0 3

variable {D : I → Derivation ℝ A A} {G : I → Block A} {q g : Block A} {v : A}

theorem projected (h : EulerPair.MetricFamily D G q g v) (ht : TorsionFree (spatial G))
    (σ : Equiv.Perm J) :
    ∃ c : A, (c = 2 ∨ c = -2 ∨ c = 1 ∨ c = -1) ∧
    ∀ i j, q * alt (permute (lower (spatial D) (spatial G) g) σ) i j =
      c • field D G i.succ j.succ := by
  have hr := symmetries (spatial D) (spatial G) g
    (fun i j => h.commute i.succ j.succ) ht h.symm (fun i => h.parallel i.succ)
  obtain ⟨c,hc,he⟩ := project hr σ
  refine ⟨c,hc,fun i j => ?_⟩
  have e : alt (permute (lower (spatial D) (spatial G) g) σ) i j =
      c • (g * field D G i.succ j.succ) := Matrix.ext fun a b => he i j a b
  rw [e,Matrix.mul_smul,← Matrix.mul_assoc,inverse_left g q h.inverse,one_mul]

theorem pontryagin_only (h : EulerPair.MetricFamily D G q g v)
    (ht : TorsionFree (spatial G)) (σ τ : Equiv.Perm J) :
    let R := lower (spatial D) (spatial G) g
    ∃ c d : A, (c = 2 ∨ c = -2 ∨ c = 1 ∨ c = -1) ∧
      (d = 2 ∨ d = -2 ∨ d = 1 ∨ d = -1) ∧
      oriented q (permute R σ) (permute R τ) = (c*d) * pontryagin D G := by
  obtain ⟨c,hc,hs⟩ := projected h ht σ
  obtain ⟨d,hd,hk⟩ := projected h ht τ
  refine ⟨c,d,hc,hd,?_⟩
  simp only [oriented,cross,hs,hk,pontryagin,fourForm,paired,tracePair,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  norm_num
  rw [show (2 : J).succ = 3 from rfl,show (3 : J).succ = 4 from rfl,
    trace_mul_comm (field D G 3 4),trace_mul_comm (field D G 2 4),
    trace_mul_comm (field D G 2 3) (field D G 1 4)]
  ring

end
end FromAxioms.OddContractions
