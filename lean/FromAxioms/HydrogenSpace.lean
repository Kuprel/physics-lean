import FromAxioms.HydrogenRadial
import FromAxioms.Schrodinger3

/-!
# The three-dimensional Coulomb Hamiltonian

Use the static potential of opposite charges and the same differential
operator as for the free wave packets. A solid harmonic times a radial
factor separates the equation on the complement of the nucleus.
-/
namespace FromAxioms.HydrogenSpace

open Real Schrodinger3 HydrogenRadial RadialGrowth MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace SchwartzMap
noncomputable section

def line (x : Space) (i : Fin 3) (s : ℝ) := x + s • axis i
def radius (x : Space) (i : Fin 3) (s : ℝ) := ‖line x i s‖
def along (P : Space → ℝ) (x : Space) (i : Fin 3) (s : ℝ) := P (line x i s)
def D (P : Space → ℝ) (x : Space) (i : Fin 3) := deriv (along P x i) 0
def D₂ (P : Space → ℝ) (x : Space) (i : Fin 3) := deriv (deriv (along P x i)) 0

structure Solid (l : ℕ) (P : Space → ℝ) : Prop where
  continuous : Continuous P
  smooth : ∀ x i, ContDiff ℝ ∞ (along P x i)
  scale : ∀ (t : ℝ) (x : Space), P (t • x) = t^l * P x
  euler : ∀ x, (∑ i, x i * D P x i) = l * P x
  harmonic : ∀ x, (∑ i, D₂ P x i) = 0

def spatial (P : Space → ℝ) (u : ℝ → ℝ) (x : Space) : ℂ := ↑(P x * u ‖x‖)

def operator (m γ : ℝ) (ψ : Space → ℂ) (x : Space) :=
  free m ψ x - ((γ/‖x‖ : ℝ) : ℂ) * ψ x

def coupling (q ε : ℝ) := q^2 / (4*π*ε)

theorem attractive (q ε : ℝ) (x : Space) :
    QEDCoulomb.potential q (-q) ε x = -(coupling q ε / ‖x‖) := by
  unfold QEDCoulomb.potential coupling
  ring

open FourierTransform in
theorem exchange (ξ q ε : ℝ) (φ : 𝓢(Space, ℂ)) :
    (∫ k, QEDCoulomb.staticKernel ξ q (-q) ε k • (𝓕 φ) k) =
      ∫ x, -(coupling q ε / ‖x‖) • φ x := by
  simp only [QEDCoulomb.coulomb_from_exchange,attractive]

theorem with_potential (m q ε : ℝ) (ψ : Space → ℂ) (x : Space) :
    operator m (coupling q ε) ψ x =
      free m ψ x + (QEDCoulomb.potential q (-q) ε x : ℂ) * ψ x := by
  simp [operator,attractive,sub_eq_add_neg]

theorem radius_deriv (x : Space) (i : Fin 3) (s : ℝ) (hs : radius x i s ≠ 0) :
    HasDerivAt (radius x i) ((x i + s)/radius x i s) s := by
  have ha : HasDerivAt (line x i) (axis i) s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (axis i)).const_add x
  have he : ⟪line x i s,axis i⟫ = x i + s := by
    simp [line,axis,EuclideanSpace.inner_single_right]
  have h := ha.norm_sq.sqrt (pow_ne_zero 2 hs)
  simp only [Real.sqrt_sq (norm_nonneg _),he] at h
  apply h.congr_deriv
  change 2 * (x i + s) / (2 * radius x i s) = _
  ring

theorem radius_zero (x : Space) (i : Fin 3) : radius x i 0 = ‖x‖ := by
  simp [radius,line]

variable {u : ℝ → ℝ} {P : Space → ℝ} {x : Space} {l : ℕ}

theorem second_line (hp : Solid l P) (hu : ContDiff ℝ ∞ u) (hx : x ≠ 0) (i : Fin 3) :
    QuantumField.second (fun s : ℝ => spatial P u (line x i s)) 0 =
      ((D₂ P x i * u ‖x‖ + x i * D P x i * (2 * deriv u ‖x‖ / ‖x‖) +
        x i ^ 2 * (P x * (deriv (deriv u) ‖x‖ / ‖x‖^2 - deriv u ‖x‖ / ‖x‖^3)) +
        P x * deriv u ‖x‖ / ‖x‖ : ℝ) : ℂ) := by
  let R := radius x i
  let A := along P x i
  let B := fun s => deriv A s * u (R s) + A s * (deriv u (R s) * ((x i + s)/R s))
  have ha := hp.smooth x i
  have hr : R 0 ≠ 0 := by rw [show R 0 = ‖x‖ from radius_zero x i]; exact norm_ne_zero_iff.mpr hx
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), R s ≠ 0 :=
    (radius_deriv x i 0 hr).continuousAt.eventually_ne hr
  have h1 : deriv (fun s => spatial P u (line x i s)) =ᶠ[𝓝 (0:ℝ)] fun s => (B s : ℂ) := by
    filter_upwards [hnear] with s hs
    have hR := radius_deriv x i s hs
    exact ((RadialGrowth.derivative ha s).mul
      ((RadialGrowth.derivative hu (R s)).comp s hR)).ofReal_comp.deriv
  have hR := radius_deriv x i 0 hr
  have ht := ((RadialGrowth.derivative (smooth_deriv ha) 0).mul
    ((RadialGrowth.derivative hu (R 0)).comp 0 hR)).add
    ((RadialGrowth.derivative ha 0).mul
      (((RadialGrowth.derivative (smooth_deriv hu) (R 0)).comp 0 hR).mul
        (((hasDerivAt_id' (0:ℝ)).const_add (x i)).div hR hr)))
  rw [QuantumField.second,h1.deriv_eq]
  apply HasDerivAt.deriv
  apply ht.ofReal_comp.congr_deriv
  congr 1
  have hnorm := norm_ne_zero_iff.mpr hx
  have ha0 : along P x i 0 = P x := by simp [along,line]
  simp only [Pi.mul_apply,Pi.div_apply,Function.comp_apply,R,ha0,radius_zero,D,D₂]
  field_simp
  ring

theorem separated (hp : Solid l P) (hu : ContDiff ℝ ∞ u) (hx : x ≠ 0) :
    Schrodinger3.laplacian (spatial P u) x =
      ((P x * (deriv (deriv u) ‖x‖ + 2*(l+1:ℝ)/‖x‖ * deriv u ‖x‖) : ℝ) : ℂ) := by
  unfold Schrodinger3.laplacian
  change (∑ i, QuantumField.second (fun s => spatial P u (line x i s)) 0) = _
  simp only [second_line hp hu hx,← Complex.ofReal_sum,Finset.sum_add_distrib,
    ← Finset.sum_mul,hp.harmonic,hp.euler,← EuclideanSpace.real_norm_sq_eq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  have hn := norm_ne_zero_iff.mpr hx
  push_cast
  field_simp
  ring

theorem eigen {m γ E : ℝ} (hp : Solid l P) (h : State m γ E l u) (hx : x ≠ 0) :
    operator m γ (spatial P u) x = (E : ℂ) * spatial P u x := by
  rw [operator,free,separated hp h.smooth hx,spatial]
  have he := congrArg Complex.ofReal (h.eigen ‖x‖ (norm_pos_iff.mpr hx))
  unfold channel at he
  push_cast at he ⊢
  linear_combination (P x : ℂ) * he

/-- Finite radial norm suffices for finite probability mass in actual
three-dimensional volume. A continuous angular factor is bounded on
the unit sphere. -/
theorem spatial_norm (hp : Solid l P) (hu : ContDiff ℝ ∞ u) (hi : Normalizable l u) :
    Integrable (fun x => ‖spatial P u x‖^2) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  have hb (x : Space) (hx : x ≠ 0) : ‖P x‖ ≤ ‖x‖^l * C := by
    let y := ‖x‖⁻¹ • x
    have h := norm_ne_zero_iff.mpr hx
    have hy : y ∈ Metric.sphere (0:Space) 1 := by
      simp [y,norm_smul,h]
    have hP : P x = ‖x‖^l * P y := by rw [← hp.scale]; simp [y,h]
    rw [hP,norm_mul,norm_pow,norm_norm]
    exact mul_le_mul_of_nonneg_left (hC _ hy) (by positivity)
  let F := fun r : ℝ => (r^l*C)^2 * (u r)^2
  have hF : Integrable (fun x : Space => F ‖x‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure Space) (f := F)).mpr
    have hn : Module.finrank ℝ Space = 3 := by simp [Space,QEDCoulomb.Space]
    have he : (fun y : ℝ => y ^ (Module.finrank ℝ Space - 1) • F y) =
        fun r => C^2 * (r^(2*l+2) * (u r)^2) := by
      funext r
      simp only [hn,F,smul_eq_mul]
      ring
    rw [he]
    exact hi.const_mul _
  have hc := hp.continuous
  have hc' := hu.continuous
  apply hF.mono' (by unfold spatial; fun_prop)
  have hn : ∀ᵐ x : Space, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),spatial,Complex.norm_real,norm_mul,
    mul_pow,Real.norm_eq_abs (u ‖y‖),sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb y hy) 2) (sq_nonneg _)

end
end FromAxioms.HydrogenSpace
