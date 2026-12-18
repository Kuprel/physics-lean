import math.OrbitGrid
import math.RuelleGap

/-!
# Energy and momentum transfer under spacetime smearing

An integrable smearing tests the difference between the final and initial
frequencies. First integrate two finite character sums, then use strong
convergence and the operator norm bound. This works for singular spectral
measures and arbitrary spectral multiplicities.
-/
namespace Theory.Ruelle.World
open MeasureTheory Filter SpectralCharacters Set
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (W : World H) (f : Event → ℂ)

def symbol (k : Event) := ∫ a, f a * e (W.frame a) k

def Smear (A B : Op H) :=
  ∀ x y, ⟪y, B x⟫_ℂ = ∫ a, f a * ⟪W.U (-a) y, A (W.U (-a) x)⟫_ℂ

theorem char_diff (p q a : Event) :
    conj (e (W.frame (-a)) q) * e (W.frame (-a)) p = e (W.frame a) (q-p) := by
  simp only [e, map_neg, neg_apply, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, map_sub, Complex.ofReal_sub,
    Complex.ofReal_neg]
  congr 1
  ring

theorem char_mem (hf : Integrable f) (p : Event) :
    Integrable (fun a => f a * e (W.frame a) p) := by
  have hc : Continuous (fun a => e (W.frame a) p) := by
    simpa [Function.comp_def] using (continuous_character W p).comp continuous_neg
  exact hf.norm.mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (ae_of_all _ fun a => by simp [SpectralCharacters.unit])

theorem finite_transfer (hf : Integrable f) (A : Op H) (s r : Finset Event)
    (v w : Event → H) (c : ℂ) (h : ∀ p ∈ s, ∀ q ∈ r, W.symbol f (q-p) = c) :
    (∫ a, f a * ⟪packetSum r w (W.frame (-a)), A (packetSum s v (W.frame (-a)))⟫_ℂ) =
      c * ⟪packetSum r w 0, A (packetSum s v 0)⟫_ℂ := by
  let term := fun p q a => (f a * e (W.frame a) (q-p)) * ⟪w q, A (v p)⟫_ℂ
  have hi p q : Integrable (term p q) := (W.char_mem f hf _).mul_const _
  have eq (a) : f a * ⟪packetSum r w (W.frame (-a)), A (packetSum s v (W.frame (-a)))⟫_ℂ =
      ∑ p ∈ s, ∑ q ∈ r, term p q a := by
    simp only [packetSum, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right, Finset.mul_sum, term, ← W.char_diff]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  simp_rw [eq]
  rw [integral_finsetSum s (fun p _ => integrable_finsetSum _ (fun q _ => hi p q))]
  have ez (t : Finset Event) (z : Event → H) : packetSum t z 0 = ∑ p ∈ t, z p := by
    simp [packetSum, SpectralCharacters.e]
  rw [ez, ez, map_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [integral_finsetSum r (fun q _ => hi p q)]
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  unfold term
  rw [integral_mul_const]
  exact congrArg (fun d => d * ⟪w q, A (v p)⟫_ℂ) (h p hp q hq)

variable {W f} {A B : Op H} [CompleteSpace H]

theorem Smear.constant (h : W.Smear f A B) (hf : Integrable f) (x y : H) (c : ℂ)
    (hs : ∀ p ∈ W.spec x, ∀ q ∈ W.spec y, W.symbol f (q-p) = c) :
    ⟪y,B x⟫_ℂ = c * ⟪y, A x⟫_ℂ := by
  obtain ⟨X⟩ := sampling W x
  obtain ⟨Y⟩ := sampling W y
  let u := fun n a => packetSum (X.cells n) (X.value n) (W.frame (-a))
  let v := fun n a => packetSum (Y.cells n) (Y.value n) (W.frame (-a))
  let F := fun n a => f a * ⟪v n a, A (u n a)⟫_ℂ
  have hm (n) : AEStronglyMeasurable (F n) volume := by
    have hu : Continuous (u n) := continuous_packetSum W _ _
    have hv : Continuous (v n) := continuous_packetSum W _ _
    exact hf.aestronglyMeasurable.mul
      (hv.inner (𝕜 := ℂ) (A.continuous.comp hu)).aestronglyMeasurable
  have hb n : ∀ᵐ a, ‖F n a‖ ≤ ‖f a‖ * (‖y‖ * (‖A‖ * ‖x‖)) := by
    refine ae_of_all _ fun a => ?_
    unfold F
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_inner_le_norm _ _).trans
    have hu := A.le_opNorm (u n a)
    rw [show ‖u n a‖ = ‖x‖ from X.norm _ _] at hu
    rw [show ‖v n a‖ = ‖y‖ from Y.norm _ _]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  have ht : ∀ᵐ a, Tendsto (fun n => F n a) atTop
      (𝓝 (f a * ⟪W.U (-a) y, A (W.U (-a) x)⟫_ℂ)) :=
    ae_of_all _ (fun a => ((Y.limit (W.frame (-a))).inner (𝕜 := ℂ)
      (A.continuous.continuousAt.tendsto.comp (X.limit (W.frame (-a))))).const_mul (f a))
  have e (n) : (∫ a, F n a) = c * ⟪packetSum (Y.cells n) (Y.value n) 0,
      A (packetSum (X.cells n) (X.value n) 0)⟫_ℂ :=
    W.finite_transfer f hf A _ _ _ _ c fun p hp q hq => hs p (X.support n p hp) q (Y.support n q hq)
  rw [h]
  apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ hm
    (hf.norm.mul_const _) hb ht)
  simp_rw [e]
  simpa only [Function.comp_def, W.D.zero] using
    ((Y.limit 0).inner (𝕜 := ℂ) (A.continuous.continuousAt.tendsto.comp (X.limit 0))).const_mul c

theorem Smear.vanish (h : W.Smear f A B) (hf : Integrable f) (x y : H)
    (hs : ∀ p ∈ W.spec x, ∀ q ∈ W.spec y, W.symbol f (q-p) = 0) :
    ⟪y,B x⟫_ℂ = 0 := by simpa using h.constant hf x y 0 hs

end
end Theory.Ruelle.World
