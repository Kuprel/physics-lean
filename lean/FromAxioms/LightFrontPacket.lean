import FromAxioms.LightFrontPhase
import FromAxioms.LightFrontShell
import FromAxioms.ScalarWedge
import FromAxioms.NullWedgePackets

/-!
# Scalar one-particle vectors in rapidity and transverse momentum

Pull the scalar smearings back along the shell parametrization. No
momentum point is missed by the real wedge smearings, as may be seen
by a positive bump localized where the plane wave has positive real
part.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

abbrev One := Lp ℂ 2 (volume : Measure Parameters)
abbrev Plane := ℝ × ℝ

def momentum (s : ℝ) := Real.exp s ^ 2

theorem momentum_pos (s : ℝ) : 0 < momentum s := sq_pos_of_pos (Real.exp_pos s)

theorem momentum_meas : Measurable momentum := by unfold momentum;fun_prop

def chart (z : Parameters) : Parameters := (momentum z.1,z.2)

theorem embedding : MeasurableEmbedding chart := by
  have c : Continuous chart := by unfold chart momentum; fun_prop
  apply c.measurableEmbedding
  rintro ⟨s,u⟩ ⟨t,v⟩ h
  obtain ⟨e,rfl⟩ := Prod.mk.inj h
  exact congrArg (fun r => (r,u)) (Real.exp_injective
    ((sq_eq_sq₀ (Real.exp_pos s).le (Real.exp_pos t).le).mp e))

def amplitude (m : ℝ) (f : Test) (p : Parameters) := packet f (point m p) 0

theorem amp_cont (m : ℝ) (f : Test) : Continuous (amplitude m f) := by
  have h : Continuous (fun p => (point m p,(0:ℂ))) :=
    (LightFrontShell.continuous m).prodMk continuous_const
  have e := (packet_cont f).comp h
  exact e

theorem amp_mem (m : ℝ) (f : Test) :
    MemLp (amplitude m f) 2 (volume : Measure Parameters) :=
  (ScalarWedge.square_integrable (LightFrontShell.spectrum m) f).comp_of_map
    (LightFrontShell.continuous m).measurable.aemeasurable

def ket (m : ℝ) (f : Test) : One := (amp_mem m f).toLp _

theorem ket_ae (m : ℝ) (f : Test) : ⇑(ket m f) =ᵐ[volume] amplitude m f :=
  (amp_mem m f).coeFn_toLp

theorem gram (m : ℝ) (f g : Test) :
    ⟪ket m f,ket m g⟫_ℂ = cov (LightFrontShell.spectrum m) f g := by
  have e := integral_map (μ := LightFrontShell.measure)
    (LightFrontShell.continuous m).measurable.aemeasurable
    (WeylVacuum.finite_pair (LightFrontShell.spectrum m) f g).aestronglyMeasurable
  rw [L2.inner_def]
  refine Eq.trans ?_ e.symm
  refine integral_congr_ae ?_
  filter_upwards [ket_ae m f,ket_ae m g] with p hf hg
  simp only [hf,hg,amplitude,RCLike.inner_apply,mul_comm]

theorem ket_sum (m : ℝ) (f g : Test) : ket m (f+g) = ket m f + ket m g := by
  apply Lp.ext
  filter_upwards [ket_ae m (f+g),ket_ae m f,ket_ae m g,Lp.coeFn_add (ket m f) (ket m g)]
    with p a b c d
  simp only [a,d,Pi.add_apply,b,c,amplitude,WeylVacuum.sum_packet]

theorem ket_scale (m r : ℝ) (f : Test) : ket m (r • f) = r • ket m f := by
  apply Lp.ext
  filter_upwards [ket_ae m (r • f),ket_ae m f,Lp.coeFn_smul r (ket m f)] with p a b c
  simp only [a,c,b,Pi.smul_apply,amplitude,packet,Submodule.coe_smul_of_tower,smul_smul,
    smul_eq_mul,← integral_smul]

def smear (m : ℝ) : Test →ₗ[ℝ] One where
  toFun := ket m
  map_add' := ket_sum m
  map_smul' := ket_scale m

theorem visible (p : X) : ∃ f : Test, packet f p 0 ≠ 0 := by
  let c := fun u => (wave p 0 u).re
  have g : Continuous (wave p 0) := by unfold wave phase;fun_prop
  have h : Continuous c := continuous_re.comp g
  have j : 0 < c 0 := by simp [c,wave,phase]
  have k : Continuous (fun t : ℝ => ((t,t),(0:Plane))) := by fun_prop
  have l : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < c ((t,t),0) := by
    have d : Tendsto (fun t : ℝ => c ((t,t),0)) (𝓝 0) (𝓝 (c 0)) :=
      (h.comp k).continuousAt
    exact (d.eventually (lt_mem_nhds j)).filter_mono nhdsWithin_le_nhds
  have a : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,e⟩ := (a.and l).exists
  let u : X := ((t,t),0)
  have he : 0 < c u := e
  have openW : IsOpen wedge :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_fst))
  have n : wedge ∩ {v | 0 < c v} ∈ 𝓝 u :=
    inter_mem (openW.mem_nhds (show u ∈ wedge from ⟨ht,ht⟩))
      ((isOpen_lt continuous_const h).mem_nhds he)
  obtain ⟨b,hb,compact,d,r,w⟩ := exists_contDiff_tsupport_subset (n:=⊤) n
  let f : Test := ⟨b,d,compact,hb.trans inter_subset_left⟩
  have pos : 0 < ∫ v, b v * c v := by
    refine (d.continuous.mul h).integral_pos_of_hasCompactSupport_nonneg_nonzero
      compact.mul_right (fun v => ?_) (x:=u) (by simpa [w] using he.ne')
    by_cases hv : v ∈ tsupport b
    · exact mul_nonneg (r (mem_range_self v)).1 (le_of_lt (hb hv).2)
    simp [image_eq_zero_of_notMem_tsupport hv]
  refine ⟨f,fun eq => pos.ne ?_⟩
  have a := (integral_re (test_integrable f g)).trans (congrArg re eq)
  simpa only [RCLike.re_to_complex,f,c,real_smul,re_ofReal_mul,zero_re] using a.symm

theorem sees (m : ℝ) {x : One} (h : ∀ f, ∀ᵐ p, x p = 0 ∨ amplitude m f p = 0) :
    x = 0 := by
  let U := fun f => {p | amplitude m f p ≠ 0}
  have o (f) : IsOpen (U f) := isOpen_ne_fun (amp_cont m f) continuous_const
  have cover : (univ : Set Parameters) ⊆ ⋃ f, U f := by
    intro p _
    obtain ⟨f,b⟩ := visible (point m p)
    exact mem_iUnion.mpr ⟨f,b⟩
  obtain ⟨s,hs,hc⟩ := isLindelof_univ.elim_countable_subcover _ o cover
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have all : ∀ᵐ p, ∀ f ∈ s, x p = 0 ∨ amplitude m f p = 0 :=
    (ae_ball_iff hs).mpr (fun f _ => h f)
  filter_upwards [all] with p hp
  obtain ⟨f,hf,hp'⟩ := mem_iUnion₂.mp (hc (mem_univ p))
  exact (hp f hf).resolve_right hp'

end
end FromAxioms.LightFront
