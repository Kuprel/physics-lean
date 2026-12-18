import math.CanonicalDomains

/-!
# The canonical commutator as a quadratic form

Only the separate operator domains are needed. Move one translation
across the inner product before differentiating. This avoids taking
a derivative of the position-weighted vector.
-/
namespace Theory.Line
open MeasureTheory Complex CanonicalDomains SchrodingerMath.Fourier
open scoped InnerProductSpace
noncomputable section

abbrev H := Space ℝ

/-- A unit vector and its images under the two closed operators. -/
structure FiniteMoments (s : ℝ) (f q p : H) : Prop where
  norm : ‖f‖ = 1
  pos : (f,q) ∈ (Q (1 : ℝ)).graph
  mom : (f,p) ∈ (P s (1 : ℝ)).graph

def mean (f u : H) : ℝ := (⟪f,u⟫_ℂ).re
def centered (f u : H) : H := u - (mean f u : ℂ) • f
def variance (f u : H) : ℝ := ‖centered f u‖ ^ 2
def covariance (f u v : H) : ℝ := (⟪centered f u,centered f v⟫_ℂ).re

variable {s : ℝ} {f q p u v : H}

theorem graph_pair (G : Stone.Flow H) (hf : (f,q) ∈ (Stone.generator G).graph)
    (hu : (u,v) ∈ (Stone.generator G).graph) : ⟪q,u⟫_ℂ = ⟪f,v⟫_ℂ := by
  obtain ⟨a,ha,ha'⟩ := (LinearPMap.mem_graph_iff _).mp hf
  obtain ⟨b,hb,hb'⟩ := (LinearPMap.mem_graph_iff _).mp hu
  change a.val = f at ha
  change b.val = u at hb
  change Stone.generator G a = q at ha'
  change Stone.generator G b = v at hb'
  rw [← ha,← ha',← hb,← hb']
  exact Stone.symmetric G a b

theorem real_mean (G : Stone.Flow H) (hf : (f,q) ∈ (Stone.generator G).graph) :
    (mean f q : ℂ) = ⟪f,q⟫_ℂ := by
  apply Complex.conj_eq_iff_re.mp
  rw [inner_conj_symm,graph_pair G hf hf]

abbrev T (s : ℝ) := shiftGroup s (1 : ℝ)

theorem position_ae (hq : (f,q) ∈ (Q (1 : ℝ)).graph) :
    ⇑q =ᵐ[volume] fun x : ℝ => (x : ℂ) * f x := by
  simpa only [symbol,Real.inner_apply,mul_one] using (position_maximal _ _ _).mp hq

theorem translated (s t : ℝ) (f : H) :
    ⇑((T s).U t f) =ᵐ[volume] fun x : ℝ => f (x - t*s) := by
  simpa only [smul_eq_mul,mul_one] using translations s (1 : ℝ) t f

theorem translated_position (hq : (f,q) ∈ (Q (1 : ℝ)).graph) (s t : ℝ) :
    ((T s).U t f,(T s).U t q + (↑(t*s) : ℂ) • (T s).U t f) ∈ (Q (1 : ℝ)).graph := by
  apply (position_maximal _ _ _).mpr
  filter_upwards [Lp.coeFn_add ((T s).U t q) ((↑(t*s) : ℂ) • (T s).U t f),
    Lp.coeFn_smul (↑(t*s) : ℂ) ((T s).U t f),translated s t f,translated s t q,
    Weyl.Model.shifted (t*s) (position_ae hq)] with x h1 h2 h3 h4 h5
  simp only [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,h4,h5,h3,
    symbol,Real.inner_apply,mul_one,Complex.ofReal_sub]
  ring

namespace FiniteMoments
variable (h : FiniteMoments s f q p)
include h

theorem unit : ⟪f,f⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,h.norm]; norm_num

theorem q_mean : (mean f q : ℂ) = ⟪f,q⟫_ℂ := real_mean _ h.pos
theorem p_mean : (mean f p : ℂ) = ⟪f,p⟫_ℂ := real_mean _ h.mom

theorem shift_pair (t : ℝ) :
    ⟪q,(T s).U t f⟫_ℂ = ⟪(T s).U (-t) f,q⟫_ℂ + (↑(t*s) : ℂ) * ⟪f,(T s).U t f⟫_ℂ := by
  rw [graph_pair _ h.pos (translated_position h.pos s t),inner_add_right,inner_smul_right,
    Stone.move (T s) f q]

theorem shift_derivative :
    HasDerivAt (fun t => (T s).U t f) (-I • p) 0 := by
  obtain ⟨x,hx,hp⟩ := (LinearPMap.mem_graph_iff _).mp h.mom
  change x.val = f at hx
  change Stone.generator (T s) x = p at hp
  rw [← hx,← hp]
  exact Stone.at_zero (T s) x

theorem commutator : (⟪q,p⟫_ℂ).im = s/2 := by
  have hf := h.shift_derivative
  have hn : HasDerivAt (fun t => (T s).U (-t) f) (I • p) 0 := by
    have d : HasDerivAt (fun t => (T s).U t f) (-I • p) (-(0:ℝ)) := by simpa using hf
    simpa only [Function.comp_def,one_smul,neg_smul,neg_neg] using
      d.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
  have hl := (hasDerivAt_const (0 : ℝ) q).inner ℂ hf
  have hr := (hn.inner ℂ (hasDerivAt_const (0 : ℝ) q)).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const s).ofReal_comp.mul
      ((hasDerivAt_const (0 : ℝ) f).inner ℂ hf))
  simp_rw [h.shift_pair] at hl
  have e := hl.unique hr
  simp only [(T s).zero,inner_smul_left,inner_smul_right,inner_zero_left,inner_zero_right,
    h.unit,conj_I,zero_add,add_zero,one_mul,zero_mul,mul_one,Complex.ofReal_zero] at e
  have a := congrArg Complex.re e
  simp [Complex.mul_re] at a
  rw [← inner_conj_symm p q,conj_im] at a
  linarith

end FiniteMoments
end
end Theory.Line
