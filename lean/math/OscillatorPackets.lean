import math.OscillatorRotation
import math.OscillatorCore

/-!
# Motion of Gaussian packets and the exact variance law
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

variable {s m w : ℝ} {f q p : H} (U : H ≃ₗᵢ[ℂ] H)

theorem mean_invariant (f q : H) : mean (U f) (U q) = mean f q := by
  rw [mean,mean,U.inner_map_map]

theorem centered_invariant (f q : H) :
    centered (U f) (U q) = U (centered f q) := by
  rw [centered,mean_invariant,centered,map_sub,map_smul]

theorem variance_invariant (f q : H) : variance (U f) (U q) = variance f q := by
  rw [variance,variance,centered_invariant,U.norm_map]

theorem mean_linear (f q p : H) (a b : ℝ) :
    mean f ((a:ℂ) • q + (b:ℂ) • p) = a * mean f q + b * mean f p := by
  simp only [mean,inner_add_right,inner_smul_right,add_re,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero]

theorem centered_linear (f q p : H) (a b : ℝ) :
    centered f ((a:ℂ) • q + (b:ℂ) • p) =
      (a:ℂ) • centered f q + (b:ℂ) • centered f p := by
  rw [centered,centered,centered,mean_linear]
  push_cast
  module

theorem multiple {c : ℂ} (he : centered f p = c • centered f q) (a b : ℝ) :
    centered (U f) (U ((a:ℂ) • q + (b:ℂ) • p)) =
      ((a:ℂ) + b*c) • U (centered f q) := by
  rw [centered_invariant,centered_linear,he,smul_smul,← add_smul,map_smul]

theorem gaussian_linear {a b d e : ℝ} (hs : 0 < s) (h : FiniteMoments s f q p)
    (hg : Gaussian f) (h' : FiniteMoments s (U f) (U ((a:ℂ) • q + (b:ℂ) • p))
      (U ((d:ℂ) • q + (e:ℂ) • p))) : Gaussian (U f) := by
  obtain ⟨c,hc⟩ := (h.equality_iff hs.ne').mp (h.eq_of_gaussian hs.ne' hg)
  have hn : (a:ℂ) + b * c ≠ 0 := by
    intro hz
    exact (h'.nonzero hs.ne').1 (by rw [multiple U hc,hz,zero_smul])
  apply h'.gaussian_of_eq hs
  apply (h'.equality_iff hs.ne').mpr
  refine ⟨((d:ℂ) + e*c) / ((a:ℂ)+b*c),?_⟩
  rw [multiple U hc,multiple U hc,smul_smul,div_mul_cancel₀ _ hn]

theorem gaussian_domain (s : ℝ) (hn : ‖f‖ = 1) (hg : Gaussian f) :
    ∃ q p, FiniteMoments s f q p := by
  obtain ⟨A,B,C,ha,_,h⟩ := hg
  let φ := schwartz A B C ha
  have e : f = j φ := Lp.ext (h.trans (φ.coeFn_toLp two_ne_zero volume).symm)
  rw [e] at hn ⊢
  exact ⟨_,_,hn,position_test _ φ,momentum_test _ _ φ⟩


theorem orbitP_eq (m w t : ℝ) (q p : H) :
    orbitP m w t q p = (↑(-(m*w*Real.sin (w*t)):ℝ):ℂ) • q +
      (↑(Real.cos (w*t)):ℂ) • p := by
  rw [orbitP,ofReal_neg,neg_smul,add_comm,sub_eq_add_neg]

variable (hs : 0 < s) (hm : 0 < m) (hw : 0 < w)

/-- Strong Schrödinger equation on the full Hamiltonian domain.
The initial pair (f,g) lies in the graph exactly when H f = g. -/
theorem schrodinger {g : H} (hg : (f,g) ∈ (hamiltonian hs hm hw).graph) (t : ℝ) :
    let U := (evolution (width_pos hs hm hw) w).U
    (U t f,U t g) ∈ (hamiltonian hs hm hw).graph ∧
    HasDerivAt (fun u => U u f) ((-I/(s:ℂ)) • U t g) t := by
  intro U
  constructor
  · rw [hamiltonian,diagonal_graph] at hg ⊢
    intro n
    unfold U evolution
    rw [phases,phases,hg,mul_left_comm]
  · have he := (evolution_graph hs hm hw f ((s:ℂ)⁻¹ • g)).mpr
      (by rwa [smul_inv_smul₀ (ofReal_ne_zero.mpr hs.ne')])
    simpa only [U,add_zero,map_smul,smul_smul,div_eq_mul_inv] using!
      Stone.translate _ (derivative he) t

/-- Rotation on the full joint domain. The right side of the variance
identity is computed entirely in the initial state. -/
theorem moments (h : FiniteMoments s f q p) (t : ℝ) :
    let U := (evolution (width_pos hs hm hw) w).U t
    let qt := U (orbitQ m w t q p)
    let pt := U (orbitP m w t q p)
    FiniteMoments s (U f) qt pt ∧
    mean (U f) qt = Real.cos (w*t)*mean f q + (Real.sin (w*t)/(m*w))*mean f p ∧
    mean (U f) pt = Real.cos (w*t)*mean f p - m*w*Real.sin (w*t)*mean f q ∧
    variance (U f) qt = variance f (orbitQ m w t q p) := by
  intro U qt pt
  refine ⟨rotation hs hm hw h t,?_,?_,variance_invariant U f _⟩
  · unfold qt
    rw [mean_invariant,orbitQ,mean_linear]
  · unfold pt
    rw [mean_invariant,orbitP_eq,mean_linear]
    ring

theorem packet_motion (hn : ‖f‖ = 1) (hg : Gaussian f) :
    ∃ q p, FiniteMoments s f q p ∧ ∀ t : ℝ,
      let U := (evolution (width_pos hs hm hw) w).U t
      ∃ qt pt, FiniteMoments s (U f) qt pt ∧ Gaussian (U f) ∧
        mean (U f) qt = Real.cos (w*t)*mean f q + (Real.sin (w*t)/(m*w))*mean f p ∧
        mean (U f) pt = Real.cos (w*t)*mean f p - m*w*Real.sin (w*t)*mean f q ∧
        variance (U f) qt = variance f (orbitQ m w t q p) := by
  obtain ⟨q,p,h⟩ := gaussian_domain s hn hg
  refine ⟨q,p,h,?_⟩
  intro t U
  obtain ⟨ht,hq,hp,hv⟩ := moments hs hm hw h t
  refine ⟨_,_,ht,?_,hq,hp,hv⟩
  rw [orbitP_eq] at ht
  exact gaussian_linear U hs h hg ht


theorem gaussian_smul {c : ℂ} (hc : c ≠ 0) (hg : Gaussian f) : Gaussian (c • f) := by
  obtain ⟨A,B,C,ha,hC,he⟩ := hg
  refine ⟨A,B,c*C,ha,mul_ne_zero hc hC,?_⟩
  filter_upwards [Lp.coeFn_smul c f,he] with x hx hx'
  rw [hx,Pi.smul_apply,hx',packet,packet,smul_eq_mul,mul_assoc]

theorem gaussian_ne (hg : Gaussian f) : f ≠ 0 := by
  obtain ⟨A,B,C,ha,hC,he⟩ := hg
  intro hz
  have e : (0 : ℝ → ℂ) = packet A B C :=
    Measure.eq_of_ae_eq ((Lp.coeFn_zero ℂ 2 volume).symm.trans (hz ▸ he))
      continuous_const (packet_smooth A B C).continuous
  exact (mul_ne_zero hC (exp_ne_zero _)) (congrFun e 0).symm

/-- Preservation also holds for unnormalized, nonzero packets. -/
theorem gaussian (hg : Gaussian f) (t : ℝ) :
    Gaussian ((evolution (width_pos hs hm hw) w).U t f) := by
  let c := (↑‖f‖:ℂ)
  have hc : c ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussian_ne hg))
  have hn : ‖c⁻¹ • f‖ = 1 := by
    rw [norm_smul,norm_inv]
    unfold c
    rw [norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (gaussian_ne hg))]
  obtain ⟨_,_,_,h⟩ := packet_motion hs hm hw hn (gaussian_smul (inv_ne_zero hc) hg)
  obtain ⟨_,_,_,g,_⟩ := h t
  simpa only [← map_smul,smul_inv_smul₀ hc] using gaussian_smul hc g


/-- In particular, even a chirped, unnormalized Gaussian is a strong
solution at every time. -/
theorem gaussian_solution (hg : Gaussian f) :
    ∃ g, (f,g) ∈ (hamiltonian hs hm hw).graph ∧ ∀ t : ℝ,
      let U := (evolution (width_pos hs hm hw) w).U
      Gaussian (U t f) ∧ (U t f,U t g) ∈ (hamiltonian hs hm hw).graph ∧
      HasDerivAt (fun u => U u f) ((-I/(s:ℂ)) • U t g) t := by
  obtain ⟨A,B,C,ha,hC,h⟩ := hg
  let φ := schwartz A B C ha
  have e : f = j φ := Lp.ext (h.trans (φ.coeFn_toLp two_ne_zero volume).symm)
  have hf : (f,j (differential s m w φ)) ∈ (hamiltonian hs hm hw).graph :=
    e.symm ▸ on_tests hs hm hw φ
  exact ⟨_,hf,fun t => ⟨gaussian hs hm hw ⟨A,B,C,ha,hC,h⟩ t,schrodinger hs hm hw hf t⟩⟩


end
end Theory.Oscillator
