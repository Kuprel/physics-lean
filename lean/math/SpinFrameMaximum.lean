import math.SpinFrameCalculus

/-!
# A maximum principle along the frame directions

A sum of second directional derivatives cannot equal a strictly positive
multiple of a nonzero function on the compact family. The directions
need not form a basis of the tangent space.
-/
namespace Theory.FrameCalculus
open Filter Set
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

theorem second_nonpos {f : ℝ → ℝ} (hf : ContinuousAt f 0) (hm : IsLocalMax f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! hp
  have hl := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hf
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t from hl,
      show ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0 from hm] with t h k
    exact le_antisymm k h
  rw [he.deriv.deriv_eq] at hp
  simp at hp

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : J → M}
  {f : M → V} {g : M}

theorem nonpos (hf : ContDiff ℝ 2 f) (l : V →L[ℝ] ℝ)
    (hg : g ∈ frames T) (hm : IsMaxOn (fun u => l (f u)) (frames T : Set M) g) (i : J) :
    l (X (T i) (X (T i) f) g) ≤ 0 := by
  have h (t : ℝ) : HasDerivAt (fun s => l (f (path g (T i) s)))
      (l (X (T i) f (path g (T i) t))) t :=
    l.hasFDerivAt.comp_hasDerivAt t (differentiate (hf.differentiable (by norm_num)) g _ t)
  have h' : deriv (fun s => l (f (path g (T i) s))) =
      fun t => l (X (T i) f (path g (T i) t)) := funext fun t => (h t).deriv
  have h₂ : HasDerivAt (fun t => l (X (T i) f (path g (T i) t)))
      (l (X (T i) (X (T i) f) (path g (T i) 0))) 0 :=
    l.hasFDerivAt.comp_hasDerivAt 0 (differentiate
      ((smooth hf (T i)).differentiable one_ne_zero) g _ 0)
  have hmax : IsLocalMax (fun s => l (f (path g (T i) s))) 0 := by
    refine Eventually.of_forall fun s => ?_
    simp only [start]
    exact hm (path_mem hg i s)
  have hs := second_nonpos (h 0).continuousAt hmax
  rw [h',h₂.deriv,start] at hs
  exact hs

variable [Fintype J] {c : ℝ}

theorem maximum (hT : ∀ i, star (T i) = -T i) (hf : ContDiff ℝ 2 f)
    (l : V →L[ℝ] ℝ) (hc : 0 < c)
    (he : ∀ y ∈ frames T, ∑ i, l (X (T i) (X (T i) f) y) = c * l (f y))
    (hg : g ∈ frames T) : l (f g) ≤ 0 := by
  obtain ⟨y,hy,hm⟩ := (compact hT).exists_isMaxOn ⟨g,hg⟩
    (l.continuous.comp hf.continuous).continuousOn
  refine (hm hg).trans ?_
  have hn := Finset.sum_nonpos (s := Finset.univ) fun i _ => nonpos hf l hy hm i
  rw [he y hy] at hn
  exact nonpos_of_mul_nonpos_right hn hc

theorem vanish (hT : ∀ i, star (T i) = -T i) (hf : ContDiff ℝ 2 f)
    (l : V →L[ℝ] ℝ) (hc : 0 < c)
    (he : ∀ y ∈ frames T, ∑ i, l (X (T i) (X (T i) f) y) = c * l (f y))
    (hg : g ∈ frames T) : l (f g) = 0 := by
  have hn := maximum hT hf (-l) hc (fun y hy => by simp [he y hy]) hg
  exact le_antisymm (maximum hT hf l hc he hg) (neg_nonpos.mp hn)

theorem vanish_complex (hT : ∀ i, star (T i) = -T i) (hf : ContDiff ℝ 2 f)
    (l : V →L[ℝ] ℂ) (hc : 0 < c)
    (he : ∀ y ∈ frames T, l (∑ i, X (T i) (X (T i) f) y) = c • l (f y))
    (hg : g ∈ frames T) : l (f g) = 0 := by
  have hv (k : ℂ →L[ℝ] ℝ) : k (l (f g)) = 0 := by
    refine vanish hT hf (k.comp l) hc (fun y hy => ?_) hg
    rw [← map_sum,ContinuousLinearMap.comp_apply,he _ hy,map_smul,smul_eq_mul]
    rfl
  exact Complex.ext (hv Complex.reCLM) (hv Complex.imCLM)

end
end Theory.FrameCalculus
