import math.AdSSmearing
import math.AdSGlobal
import math.PhotonMoments

/-!
# Boundary projection and global scalar reconstruction

Time is measured in AdS units. On the positive-frequency branch a
half-period of length π suffices, since radial frequencies differ by
even integers within each angular sector. Write s = t/π, so the boundary
integration measure is ds = dt/π. A real classical field is the sum of
its positive-frequency part and its conjugate.
-/
namespace Theory.AdSNormal
open MeasureTheory Set Filter Real AdSSmearing
open scoped InnerProductSpace ComplexConjugate Topology
noncomputable section

def phase (ω t : ℝ) := Complex.exp (-(ω:ℂ)*Complex.I*t)

theorem phase_d (ω t : ℝ) : HasDerivAt (phase ω) (-(ω:ℂ)*Complex.I * phase ω t) t := by
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
  apply (ht.const_mul (-(ω:ℂ)*Complex.I)).cexp.congr_deriv
  unfold phase
  ring

theorem phase_wave (ω t : ℝ) : deriv (deriv (phase ω)) t = -((ω:ℂ)^2) * phase ω t := by
  have he : deriv (phase ω) = fun s => -(ω:ℂ)*Complex.I * phase ω s :=
    funext fun s => (phase_d ω s).deriv
  rw [he, ((phase_d ω t).const_mul (-(ω:ℂ)*Complex.I)).deriv]
  linear_combination (ω:ℂ)^2 * phase ω t * Complex.I_sq

theorem phase_pair (γ : ℝ) (n m : ℕ) (s : ℝ) :
    conj (phase (2*n+γ) (π*s)) * phase (2*m+γ) (π*s) =
      PhotonMoments.harmonic ((n:ℤ)-m) s := by
  unfold phase PhotonMoments.harmonic
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

variable {J A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]

abbrev BoundarySpace (A : Type*) [NormedAddCommGroup A] :=
  Lp A 2 (volume.restrict (Ioo (0:ℝ) 1))

def harmonic (l : J → ℝ) (Δ : ℝ) (Y : J → A) (i : J × ℕ) (s : ℝ) :=
  phase (2*i.2+(l i.1+Δ)) (π*s) • Y i.1

omit [CompleteSpace A] in
theorem harmonic_mem (l : J → ℝ) (Δ : ℝ) (Y : J → A) (i : J × ℕ) :
    MemLp (harmonic l Δ Y i) 2 (volume.restrict (Ioo 0 1)) := by
  have h : Continuous (harmonic l Δ Y i) := by unfold harmonic phase; fun_prop
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  exact ((h.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

def traceMode (l : J → ℝ) (Δ : ℝ) (Y : J → A) (i : J × ℕ) : BoundarySpace A :=
  (harmonic_mem l Δ Y i).toLp _

omit [CompleteSpace A] in
theorem trace_orthonormal (l : J → ℝ) (Δ : ℝ) {Y : J → A} (hY : Orthonormal ℂ Y) :
    Orthonormal ℂ (traceMode l Δ Y) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,n⟩ ⟨j,m⟩
  rw [L2.inner_def]
  by_cases e : i = j
  · subst j
    refine Eq.trans (b := ∫ s in Ioo (0:ℝ) 1, PhotonMoments.harmonic ((n:ℤ)-m) s) ?_ ?_
    · apply integral_congr_ae
      filter_upwards [(harmonic_mem l Δ Y (i,n)).coeFn_toLp,
        (harmonic_mem l Δ Y (i,m)).coeFn_toLp] with s hn hm
      unfold traceMode
      rw [hn,hm,harmonic,harmonic,inner_smul_left,inner_smul_right,
        orthonormal_iff_ite.mp hY,ite_eq_left rfl,mul_one,phase_pair]
    · rw [PhotonMoments.angular]
      simp [sub_eq_zero]
  · rw [ite_eq_right (by simp [e])]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(harmonic_mem l Δ Y (i,n)).coeFn_toLp,
      (harmonic_mem l Δ Y (j,m)).coeFn_toLp] with s hn hm
    unfold traceMode
    rw [hn,hm,harmonic,harmonic,inner_smul_left,inner_smul_right,hY.2 e,mul_zero,mul_zero,Pi.zero_apply]

def value (d Δ : ℝ) (l : J → ℝ) (y : J → ℂ) (x t : ℝ) (i : J × ℕ) :=
  (mode d (l i.1) Δ i.2 x : ℂ) * (phase (2*i.2+(l i.1+Δ)) t * y i.1)

omit [CompleteSpace A] in
theorem boundary_limit (d Δ : ℝ) (l : J → ℝ) (Y : J → A) (i : J × ℕ) (s : ℝ) :
    Tendsto (fun x => (mode d (l i.1) Δ i.2 x / x^(Δ/2)) • harmonic l Δ Y i s)
      (𝓝[>] (0:ℝ)) (𝓝 (harmonic l Δ Y i s)) := by
  simpa using (mode_boundary d (l i.1) Δ i.2).smul_const (harmonic l Δ Y i s)

theorem reconstruct_bulk (d Δ : ℝ) (l : J → ℝ) {Y : J → A} (hY : Orthonormal ℂ Y)
    (y : J → ℂ) (x t : ℝ) (c : J × ℕ → ℂ) (hc : Summable (fun i => ‖c i‖^2))
    {L : ℂ} {D : Type*} {F : Filter D} {S : D → Finset (J × ℕ)}
    (hL : Tendsto (fun k => ∑ i ∈ S k, value d Δ l y x t i * c i) F (𝓝 L)) :
    Tendsto (fun k => ⟪finiteKernel (traceMode l Δ Y) (value d Δ l y x t) (S k),
      ∑' i, c i • traceMode l Δ Y i⟫_ℂ) F (𝓝 L) := by
  have h := trace_orthonormal l Δ hY
  exact reconstruct h (synthesis h hc).hasSum hL

end
end Theory.AdSNormal
