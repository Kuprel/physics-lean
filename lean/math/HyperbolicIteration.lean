import math.HyperbolicPrimitive

/-!
# Exponential majorants for Picard iteration at a fixed mesh
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

theorem exponential_barrier {f f' : ℝ → ℝ} {a B L t : ℝ}
    (hb : 0 ≤ B) (hd : ∀ s, HasDerivAt f (f' s) s) (hz : f a = 0)
    (h : ∀ s, |s-a| ≤ |t-a| → |f' s| ≤ B * exp (L * |s-a|) * L) :
    |f t| ≤ B * exp (L * |t-a|) := by
  obtain ⟨σ,hσ,e⟩ : ∃ σ : ℝ, |σ| = 1 ∧ a + σ * |t-a| = t := by
    rcases le_total a t with l|l
    · exact ⟨1,abs_one,by rw [abs_of_nonneg (sub_nonneg.mpr l)]; ring⟩
    exact ⟨-1,(by norm_num),by rw [abs_of_nonpos (sub_nonpos.mpr l)]; ring⟩
  have side (τ : ℝ) (ht : |τ| = 1) : τ * f t ≤ B * exp (L * |t-a|) := by
    let g := fun s => B * exp (L*s) - τ * f (a + σ*s)
    have dg (s) : HasDerivAt g
        (B * exp (L*s) * L - τ * (f' (a + σ*s) * σ)) s := by
      have p : HasDerivAt (fun y => a + σ*y) σ s := by
        simpa using (((hasDerivAt_id' s).const_mul σ).const_add a)
      have q : HasDerivAt (fun y => L*y) L s := by
        simpa using (hasDerivAt_id' s).const_mul L
      rw [mul_assoc B]
      exact (q.exp.const_mul B).sub (((hd _).comp s p).const_mul τ)
    have m : MonotoneOn g (Icc 0 |t-a|) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ..)
        (fun s _ => (dg s).continuousAt.continuousWithinAt)
        (fun s _ => (dg s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have ss : s ∈ Icc 0 |t-a| := interior_subset hs
      have es : |a + σ*s-a| = s := by
        rw [add_sub_cancel_left,abs_mul,hσ,one_mul,abs_of_nonneg ss.1]
      rw [(dg s).deriv,sub_nonneg]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,ht,one_mul,abs_mul,hσ,mul_one]
      simpa only [es] using h (a + σ*s) (es.le.trans ss.2)
    have p := m (left_mem_Icc.mpr (abs_nonneg _)) (right_mem_Icc.mpr (abs_nonneg _))
      (abs_nonneg _)
    simp [g,hz,e] at p
    linarith
  exact abs_le.mpr ⟨by linarith [side (-1) (by norm_num)],by simpa using side 1 abs_one⟩

variable {K : Set Space} {ι : Type} {n r : ℕ} {P : Expression ι}

theorem step_cap {h B : ℝ} (hh : 0 < h) (hb : 0 ≤ B)
    {f : Scalar} {t : ℝ} (hf : ∀ x, |f (t,x)| ≤ B) (b x) :
    |step h b f (t,x)| ≤ (1+h⁻¹)*B := by
  cases b with
  | none => exact (hf x).trans (le_mul_of_one_le_left hb (by simp [hh.le]))
  | some k =>
    rw [step,delta,abs_div,abs_of_pos (by positivity : 0 < 2*h)]
    refine (div_le_iff₀ (by positivity : 0 < 2*h)).mpr ((abs_sub _ _).trans ?_)
    have hu (v : ℝ) : |f ((t,x) + v • axis k)| ≤ B := by
      simpa [axis] using (hf (x + v • Pi.single k (1:ℝ)))
    refine (add_le_add (hu h) (hu (-h))).trans ?_
    have e : (1+h⁻¹)*B*(2*h) = 2*B*h + 2*B := by field_simp
    rw [e]
    nlinarith

theorem Terms.fixed (hp : Terms K n r P) (hk : IsCompact K) {h : ℝ}
    (hh : 0 < h) (a R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : Profile ι) t B, |t-a| ≤ R → 0 ≤ B → Cap n u.val t B →
      ∀ x, |P h u (t,x)| ≤ D*B := by
  induction hp with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | atom hc b j w hw _ =>
    obtain ⟨C,hc,hc'⟩ := hc.bound hk a R
    refine ⟨C*(1+h⁻¹),by positivity,fun u t B ht hb hu x => ?_⟩
    simp only [Pi.mul_apply,abs_mul,mul_assoc]
    exact mul_le_mul (hc' (t,x) ht) (step_cap hh hb (hu j w hw) b x) (abs_nonneg _) hc
  | add _ _ ep eq =>
    obtain ⟨D,d,hd⟩ := ep
    obtain ⟨E,e,he⟩ := eq
    refine ⟨D+E,add_nonneg d e,fun u t B ht hb hu x => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hd u t B ht hb hu x) (he u t B ht hb hu x))

variable [Fintype ι] {A : Coeff ι} {h : ℝ}

theorem fixed_stencil (ha : A.In K) (hk : IsCompact K) (hh : 0 < h)
    (n : ℕ) (a R : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : Vector ι), (∀ i, ContDiff ℝ ∞ (u i)) →
      ∀ t B, |t-a| ≤ R → 0 ≤ B → Cap n u t B → Cap n (stencil A h u) t (D*B) := by
  let P (p : ι × Word) (D : ℝ) := ∀ (u : Profile ι) t B, |t-a| ≤ R → 0 ≤ B →
    Cap n u.val t B → ∀ x, |jet p.2 (stencil A h u.val p.1) (t,x)| ≤ D*B
  have one (p : ι × Word) (hp : p ∈ Finset.univ ×ˢ words n) : ∃ D, P p D := by
    obtain ⟨D,_,hd⟩ := (differentiated ha hk p.2 p.1).fixed hk hh a R
    have l := mem_words.mp (Finset.mem_product.mp hp).2
    exact ⟨D,fun u t B ht hb hu => hd u t B ht hb
      fun j w hw => hu j w (hw.trans l)⟩
  obtain ⟨D,hd,d⟩ := common_bound _ P one (fun _ _ _ _ q l u t B ht hb hu x =>
    (q u t B ht hb hu x).trans (mul_le_mul_of_nonneg_right l hb))
  exact ⟨D,hd,fun u hs t B ht hb hu i w hw x => d (i,w)
    (Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_words.mpr hw⟩)
    ⟨u,hs⟩ t B ht hb hu x⟩

end
end Theory.Hyperbolic
