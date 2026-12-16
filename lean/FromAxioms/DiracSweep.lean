import FromAxioms.DiracCurrent

/-!
# Sweeping a time slice through a graph

The pullback of current flux to a graph t = g(x) has density
ρ(g(x),x) − dg(x)·j(g(x),x). Along the deformation t = s g(x),
its derivative is a spatial divergence. Only the swept current
g(x) j(s g(x),x) needs compact support, uniformly for 0 ≤ s ≤ 1.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

theorem compact_derivative {K : Set X} (hk : IsCompact K) {f : X → ℝ}
    (hf : ContDiff ℝ 1 f) (hz : ∀ x ∉ K, f x = 0) (u : X) :
    (∫ x in K, fderiv ℝ f x u) = 0 := by
  have hc := HasCompactSupport.intro hk hz
  have ho : ∀ x ∉ K, fderiv ℝ f x u = 0 := by
    intro x hx
    have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      (hk.isClosed.isOpen_compl.eventually_mem hx).mono hz
    simp [he.fderiv_eq]
  have hi : Integrable (fun x => fderiv ℝ f x u) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk ho)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ho]
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1:ℝ)) (g := f) (v := u) (by simp)
    (by simpa using hi) (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using ht

theorem sweep_integral {K : Set X} (hk : IsCompact K)
    {F G : ℝ → X → ℝ} (hf : ∀ s, Continuous (F s))
    (hg : Continuous (fun p : Event => G p.1 p.2))
    (hd : ∀ s x, HasDerivAt (fun t => F t x) (G s x) s)
    (hz : ∀ s ∈ Ioo (0:ℝ) 1, (∫ x in K, G s x) = 0) :
    (∫ x in K, F 1 x) = ∫ x in K, F 0 x := by
  have he (s) : HasDerivAt (fun t => ∫ x in K, F t x) (∫ x in K, G s x) s := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := s-1) (b := s+1) |>.prod hk).exists_bound_of_continuousOn
      hg.continuousOn
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) (bound := fun _ => M)
      (Icc_mem_nhds (by linarith : s-1 < s) (by linarith : s < s+1))
      (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
      ((hf s).continuousOn.integrableOn_compact hk)
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      ((ae_restrict_mem hk.measurableSet).mono fun x hx t ht => hM (t,x) ⟨ht,hx⟩)
      (integrableOn_const hk.measure_lt_top.ne) (Eventually.of_forall fun x t _ => hd t x)).2
  obtain ⟨s,hs,heq⟩ := exists_deriv_eq_slope (fun t => ∫ x in K, F t x) zero_lt_one
    (fun t _ => (he t).continuousAt.continuousWithinAt)
    (fun t _ => (he t).differentiableAt.differentiableWithinAt)
  rw [(he s).deriv,hz s hs,sub_zero,div_one] at heq
  exact sub_eq_zero.mp heq.symm


def stepTo (g : X → ℝ) (s : ℝ) (x : X) : Event := (s * g x,x)

def surface (ψ : Field) (g : X → ℝ) (s : ℝ) (x : X) : ℝ :=
  rho ψ (stepTo g s x) - ∑ i, s * fderiv ℝ g x (basis i) * j ψ i (stepTo g s x)

def swept (ψ : Field) (g : X → ℝ) (s : ℝ) (i : Fin 3) (x : X) : ℝ :=
  g x * j ψ i (stepTo g s x)

def rate (ψ : Field) (g : X → ℝ) (s : ℝ) (x : X) : ℝ :=
  fderiv ℝ (rho ψ) (stepTo g s x) (g x,0) -
    ∑ i, (fderiv ℝ g x (basis i) * j ψ i (stepTo g s x) +
      s * fderiv ℝ g x (basis i) * fderiv ℝ (j ψ i) (stepTo g s x) (g x,0))

namespace Solution
variable {m : ℝ} {ψ : Field} {g : X → ℝ} (h : Solution m ψ) (hg : ContDiff ℝ 1 g)
include h

theorem rate_deriv (g : X → ℝ) (s : ℝ) (x : X) :
    HasDerivAt (fun t => surface ψ g t x) (rate ψ g s x) s := by
  have he : HasDerivAt (fun t => stepTo g t x) (g x,0) s := by
    simpa only [one_mul] using! ((hasDerivAt_id' s).mul_const (g x)).prodMk (hasDerivAt_const s x)
  have hd := (h.rho_reg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s he
  refine hd.sub (HasDerivAt.fun_sum (A := fun i t =>
    t * fderiv ℝ g x (basis i) * j ψ i (stepTo g t x)) ?_)
  intro i _
  have hj := ((h.j_reg i).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s he
  simpa only [one_mul,Function.comp_def] using!
    (((hasDerivAt_id' s).mul_const (fderiv ℝ g x (basis i))).mul hj)

include hg

theorem surface_cont (s : ℝ) : Continuous (surface ψ g s) := by
  have hp : Continuous (stepTo g s) := (continuous_const.mul hg.continuous).prodMk continuous_id
  exact (h.rho_reg.continuous.comp hp).sub (continuous_finsetSum _ fun i _ =>
    (continuous_const.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
    ((h.j_reg i).continuous.comp hp))

theorem rate_cont : Continuous (fun p : Event => rate ψ g p.1 p.2) := by
  have hp : Continuous (fun p : Event => stepTo g p.1 p.2) :=
    (continuous_fst.mul (hg.continuous.comp continuous_snd)).prodMk continuous_snd
  have hv : Continuous (fun p : Event => (g p.2,(0:X))) :=
    (hg.continuous.comp continuous_snd).prodMk continuous_const
  have hd (i) : Continuous (fun p : Event => fderiv ℝ g p.2 (basis i)) :=
    ((hg.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply continuous_const
  exact (((h.rho_reg.continuous_fderiv one_ne_zero).comp hp).clm_apply hv).sub
    (continuous_finsetSum _ fun i _ =>
      ((hd i).mul ((h.j_reg i).continuous.comp hp)).add ((continuous_fst.mul (hd i)).mul
        ((((h.j_reg i).continuous_fderiv one_ne_zero).comp hp).clm_apply hv)))

theorem swept_reg (s : ℝ) (i : Fin 3) : ContDiff ℝ 1 (swept ψ g s i) :=
  hg.mul ((h.j_reg i).comp ((contDiff_const.mul hg).prodMk contDiff_id))
end Solution


namespace Solution
variable {m : ℝ} {ψ : Field} {g : X → ℝ} (h : Solution m ψ) (hg : ContDiff ℝ 1 g)
include h hg

theorem swept_deriv (s : ℝ) (x : X) (i : Fin 3) :
    fderiv ℝ (swept ψ g s i) x (basis i) =
      g x * fderiv ℝ (j ψ i) (stepTo g s x) (0,basis i) +
      (fderiv ℝ g x (basis i) * j ψ i (stepTo g s x) +
        s * fderiv ℝ g x (basis i) * fderiv ℝ (j ψ i) (stepTo g s x) (g x,0)) := by
  have hd := (hg.differentiable one_ne_zero x).hasFDerivAt
  have hp := (hd.const_smul s).prodMk (hasFDerivAt_id x)
  have he := (hd.mul (((h.j_reg i).differentiable one_ne_zero _).hasFDerivAt.comp x hp)).fderiv
  change fderiv ℝ (swept ψ g s i) x = _ at he
  rw [he]
  let L := fderiv ℝ (j ψ i) (stepTo g s x)
  change g x * L (s * fderiv ℝ g x (basis i),basis i) +
    j ψ i (stepTo g s x) * fderiv ℝ g x (basis i) = _
  have time (r : ℝ) : L (r,0) = r * L (1,0) := by
    simpa using L.map_smul r ((1:ℝ),(0:X))
  rw [show (s * fderiv ℝ g x (basis i),basis i) =
    (s * fderiv ℝ g x (basis i),(0:X)) + ((0:ℝ),basis i) by simp,map_add,time]
  rw [time (g x)]
  unfold L
  ring

theorem rate_eq (s : ℝ) (x : X) :
    rate ψ g s x = -∑ i, fderiv ℝ (swept ψ g s i) x (basis i) := by
  have ht : fderiv ℝ (rho ψ) (stepTo g s x) (g x,0) =
      g x * fderiv ℝ (rho ψ) (stepTo g s x) (1,0) := by
    simpa using (fderiv ℝ (rho ψ) (stepTo g s x)).map_smul (g x) ((1:ℝ),(0:X))
  have he := h.continuity_equation (stepTo g s x)
  simp only [rate,ht,h.swept_deriv hg,Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination g x * he

theorem graph_flux {K : Set X} (hk : IsCompact K)
    (hz : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i, ∀ x ∉ K, swept ψ g s i x = 0) :
    (∫ x in K, surface ψ g 1 x) = ∫ x in K, rho ψ (0,x) := by
  have hz' (s) (hs : s ∈ Ioo (0:ℝ) 1) : (∫ x in K, rate ψ g s x) = 0 := by
    have hi (i) : IntegrableOn (fun x => fderiv ℝ (swept ψ g s i) x (basis i)) K :=
      (((h.swept_reg hg s i).continuous_fderiv one_ne_zero).clm_apply continuous_const
        ).continuousOn.integrableOn_compact hk
    simp_rw [h.rate_eq hg]
    rw [integral_neg,integral_finsetSum _ (fun i _ => hi i)]
    simp only [fun i => compact_derivative hk (h.swept_reg hg s i) (hz s hs i) (basis i),
      Finset.sum_const_zero,neg_zero]
  have eq := sweep_integral hk (h.surface_cont hg) (h.rate_cont hg) (h.rate_deriv g) hz'
  simpa [surface,stepTo] using eq
end Solution


end
end FromAxioms.DiracHamiltonian
