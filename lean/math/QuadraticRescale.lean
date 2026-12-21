import math.QuadraticScattering

/-!
# Rescale time while keeping pulse area fixed

The original pulse profile is evaluated at the slow time and divided
by the duration. In the rescaled equation only the velocity of the
free packet trajectories changes. Zero velocity will describe the limit.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators Galerkin Filter Topology
open PacketFamily (Act Stationary)
open CompactDrive (covered Covers)
open scoped InnerProductSpace ContDiff ComplexConjugate

variable {I H K Λ : Type} [Fintype Λ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : ℂ} {x : I → H}
  {f : Prep I → K} {α : Act I} (J : Pulse I)

theorem real_scale (z : Λ → Fin 2 → I) (a : Λ → ℂ) (c : ℝ) (p : Prep I) :
    insertions z (fun i => (c:ℂ)*a i) t x f p = (c:ℂ) • insertions z a t x f p := by
  simp only [insertions,Finset.smul_sum,smul_add,smul_smul,map_mul,Complex.conj_ofReal]

def Pulse.compress {ε : ℝ} (e : 0 < ε) : Pulse I where
  n := J.n
  legs := J.legs
  profile := ⟨fun r j => ((ε⁻¹:ℝ):ℂ)*J.profile.val (r/ε) j, by
    constructor
    · apply contDiff_pi.mpr
      intro j
      exact contDiff_const.mul ((contDiff_pi.mp J.profile.property.1 j).comp
        (contDiff_id.div_const ε))
    obtain ⟨R,_,c⟩ := covered J.profile
    apply HasCompactSupport.intro (isCompact_Icc (a := -(ε*R)) (b := ε*R))
    intro t v
    have q : R ≤ |t/ε| := by
      rw [abs_div,abs_of_pos e,le_div_iff₀ e,mul_comm]
      exact le_of_not_ge (fun d => v (abs_le.mp d))
    funext j
    simp [c _ q]⟩

theorem Pulse.cover_smaller {R ε : ℝ} (c : Covers J.profile R) (e : 0 < ε) :
    Covers (J.compress e).profile (ε*R) := by
  intro r hr
  have q : R ≤ |r/ε| := by
    rw [abs_div,abs_of_pos e,le_div_iff₀ e,mul_comm]
    exact hr
  funext j
  change Fin J.n at j
  change ((ε⁻¹:ℝ):ℂ)*J.profile.val (r/ε) j = 0
  rw [c _ q,Pi.zero_apply,mul_zero]

variable [CompleteSpace H] (h : Stationary α x)

def Pulse.slow (ε : ℝ) : Path x (Fin J.n) where
  legs s := (J.path h).legs (ε*s)
  amplitude := J.profile.val
  continuous_legs j i := ((J.path h).continuous_legs j i).comp (continuous_const.mul continuous_id')
  continuous_amplitude := (J.path h).continuous_amplitude
  bounded := compact_size (z := fun s => (J.path h).legs (ε*s))
    (fun j i => ((J.path h).continuous_legs j i).comp (continuous_const.mul continuous_id')) J.profile

theorem Pulse.scaled {ε : ℝ} (e : 0 < ε) (s : ℝ) (p : Prep I) :
    insertions ((J.compress e).path h |>.legs (ε*s))
      ((J.compress e).path h |>.amplitude (ε*s)) t x f p =
      ((ε⁻¹:ℝ):ℂ) • insertions ((J.slow h ε).legs s) ((J.slow h ε).amplitude s) t x f p := by
  change insertions ((J.path h).legs (ε*s))
    (fun i => ((ε⁻¹:ℝ):ℂ)*J.profile.val (ε*s/ε) i) _ _ _ _ = _
  rw [mul_div_cancel_left₀ _ e.ne',real_scale]
  rfl

variable [CompleteSpace K] (m : Model t x f)

theorem Model.rescale {ε : ℝ} (e : 0 < ε) (s u : ℝ) (y : K) :
    m.propagator ((J.compress e).path h) (ε*s) (ε*u) y =
      m.propagator (J.slow h ε) s u y := by
  let P := (J.compress e).path h
  let ψ := fun r => m.propagator P (ε*s) (ε*r) y
  have w : Weak (m.test (J.slow h ε)) ψ := by
    apply (m.weak_iff _).mpr
    intro p r
    have d := (m.trace P (ε*s) y p (ε*r)).scomp r ((hasDerivAt_id' r).const_mul ε)
    have k : ε • (Complex.I * ⟪ψ r,insertions (P.legs (ε*r)) (P.amplitude (ε*r)) t x f p⟫_ℂ) =
        Complex.I * ⟪ψ r,insertions ((J.slow h ε).legs r) ((J.slow h ε).amplitude r) t x f p⟫_ℂ := by
      rw [show P = (J.compress e).path h from rfl,J.scaled h e,inner_smul_right,
        Complex.real_smul,Complex.ofReal_inv]
      have a : (ε:ℂ) ≠ 0 := by exact_mod_cast e.ne'
      field_simp
    rw [← k]
    simpa only [mul_one] using! d
  have b : Bounded ψ := ⟨‖y‖,norm_nonneg _,fun r => (m.propagator P (ε*s) (ε*r)).norm_map y |>.le⟩
  exact congrFun ((m.system _).identify s w b (x := y) ((m.system P).initial (ε*s) y)) u

end
end Theory.QuadraticWords
