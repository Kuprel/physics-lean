import FromAxioms.QuantumField
import FromAxioms.Helicity
import FromAxioms.Scales

/-!
# A regulated free model for the two tensor polarizations

Along the propagation axis use the central second difference at spacing
a = √(Gℏ) in units c = 1. The squared Hamiltonian is the positive lattice
Laplacian plus a regulated cube of it. The energy is the positive branch.
The same small-momentum error bound works for every regulator. This is a
specified free dynamics for the graviton polarizations. It does not derive
the microscopic spacing, gravitational interactions or horizon states.
-/
namespace FromAxioms.PlanckModes
open QuantumField Matrix Set Real
noncomputable section

private theorem positive_primitive {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ f u := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).hasDerivWithinAt)
      (fun t ht => hg t (interior_subset ht))
  exact hz ▸ hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu

private def err (x : ℝ) := sin x ^ 2 - x ^ 2 + x ^ 4 / 3
private def slope (x : ℝ) := 2 * sin x * cos x - 2 * x + 4 * x ^ 3 / 3

private theorem first (x : ℝ) : HasDerivAt err (slope x) x := by
  have d := hasDerivAt_id' x
  unfold err slope
  exact ((((Real.hasDerivAt_sin x).pow 2).sub (d.pow 2)).add
    ((d.pow 4).div_const 3)).congr_deriv (by ring)

private theorem second_bound (x : ℝ) :
    HasDerivAt slope (4 * (x ^ 2 - sin x ^ 2)) x := by
  have d := hasDerivAt_id' x
  unfold slope
  apply (((((Real.hasDerivAt_sin x).const_mul 2).mul (Real.hasDerivAt_cos x)).sub
    (d.const_mul 2)).add (((d.pow 3).const_mul 4).div_const 3)).congr_deriv
  linear_combination 2 * Real.sin_sq_add_cos_sq x

theorem sine_remainder (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ sin u ^ 2 - u ^ 2 + u ^ 4 / 3 ∧
    sin u ^ 2 - u ^ 2 + u ^ 4 / 3 ≤ 2 * u ^ 6 / 45 := by
  have h₀ : err 0 = 0 := by simp [err]
  have h₁ : slope 0 = 0 := by simp [slope]
  constructor
  · exact positive_primitive first h₀ (positive_primitive second_bound h₁
      (fun x _ => mul_nonneg (by norm_num) (sine_squared_error x).1)) u hu
  · have h₂ (x : ℝ) : HasDerivAt (fun y => 4 * y^5 / 15 - slope y)
        (4*x^4/3 - 4*(x^2 - sin x^2)) x := by
      exact (((((hasDerivAt_id' x).pow 5).const_mul 4).div_const 15).sub
        (second_bound x)).congr_deriv (by ring)
    have h₃ (x : ℝ) : HasDerivAt (fun y => 2 * y^6 / 45 - err y)
        (4*x^5/15 - slope x) x := by
      exact (((((hasDerivAt_id' x).pow 6).const_mul 2).div_const 45).sub
        (first x)).congr_deriv (by ring)
    exact sub_nonneg.mp (positive_primitive h₃ (by simp [h₀])
      (positive_primitive h₂ (by simp [h₁]) (fun x _ => by linarith [(sine_squared_error x).2]))
      u hu)

def regulator (r : ℕ) : ℝ := 1 / (r + 1 : ℝ)
def freq (a : ℝ) (r : ℕ) (p : ℝ) :=
  Real.sqrt (latticeMomentum p a ^ 2 + regulator r * a ^ 4 * latticeMomentum p a ^ 6)

theorem squared (a : ℝ) (r : ℕ) (p : ℝ) :
    freq a r p ^ 2 = latticeMomentum p a ^ 2 + regulator r * a ^ 4 * latticeMomentum p a ^ 6 := by
  unfold freq regulator
  exact Real.sq_sqrt (by positivity)

theorem frequency_error {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (r : ℕ) :
    |freq a r p ^ 2 / p ^ 2 - 1 - (-1/12) * (a^2 * p^2)| ≤
      (361/360) * (a^2 * p^2)^2 := by
  let u := p*a/2
  let z := latticeMomentum p a
  have hz : z^2 ≤ p^2 := by
    have h := (continuum_error 0 p a ha.ne').1
    exact sub_nonneg.mp (by simpa [z] using h : 0 ≤ p^2 - z^2)
  have h₆ : z^6 ≤ p^6 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hz 3
  have hu := sine_remainder u (by unfold u; positivity)
  have e : z^2 - p^2 + a^2*p^4/12 = 4/a^2 * (sin u^2 - u^2 + u^4/3) := by
    unfold z u latticeMomentum
    field_simp
    ring
  have hl : 0 ≤ z^2 - p^2 + a^2*p^4/12 := by
    rw [e]
    exact mul_nonneg (by positivity) hu.1
  have hb : z^2 - p^2 + a^2*p^4/12 ≤ a^4*p^6/360 := by
    rw [e]
    refine (mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ 4/a^2)).trans_eq ?_
    unfold u
    field_simp
    ring
  have hr : regulator r ≤ 1 := by
    rw [regulator,div_le_iff₀ (by positivity)]
    simp
  have hreg : regulator r * a^4 * z^6 ≤ a^4 * p^6 :=
    mul_le_mul (mul_le_of_le_one_left (by positivity) hr) h₆ (by positivity) (by positivity)
  have hnn : 0 ≤ regulator r * a^4 * z^6 := by unfold regulator; positivity
  rw [squared,abs_le]
  change -_ ≤ (z^2 + regulator r * a^4 * z^6) / p^2 - _ - _ ∧
    (z^2 + regulator r * a^4 * z^6) / p^2 - _ - _ ≤ _
  constructor <;> field_simp <;> linarith [show 0 ≤ a^4*p^6 by positivity]

def energy (G h : ℝ) (r : ℕ) (p : ℝ) := freq (Real.sqrt (G*h)) r p

theorem dispersion {G h : ℝ} (hg : 0 < G) (hh : 0 < h) :
    ∃ α C q₀ : ℝ, 0 ≤ C ∧ 0 < q₀ ∧ q₀ < 1 ∧ ∀ (r : ℕ) (p : ℝ), 0 < p →
      let q := G*h*p^2
      0 < q → q ≤ q₀ → |energy G h r p ^ 2 / p^2 - 1 - α*q| ≤ C*q^2 := by
  refine ⟨-1/12,361/360,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  intro r p hp q _ _
  have hb := frequency_error (Real.sqrt_pos.mpr (mul_pos hg hh)) hp r
  rwa [Real.sq_sqrt (mul_pos hg hh).le] at hb

def stiffness (a : ℝ) (r : ℕ) (f : ℝ → ℂ) (x : ℝ) :=
  -latticeLaplacian a f x -
    ((regulator r * a^4 : ℝ) : ℂ) * ((latticeLaplacian a)^[3] f) x

theorem stiffness_spectrum (a p ω t x : ℝ) (r : ℕ) (ha : a ≠ 0) :
    stiffness a r (wave p ω t) x = (freq a r p : ℂ)^2 * wave p ω t x := by
  have h : ∀ (c : ℂ) (f : ℝ → ℂ), latticeLaplacian a (c • f) =
      c • latticeLaplacian a f := by
    intro c f
    funext y
    simp [latticeLaplacian]
    ring
  have he : latticeLaplacian a (wave p ω t) =
      (-((latticeMomentum p a : ℂ)^2)) • wave p ω t :=
    funext fun y => lattice_laplacian_plane_wave _ _ _ _ _ ha
  rw [stiffness, ← Complex.ofReal_pow,squared]
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,he,h,
    Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

theorem from_dynamics (a p ω t x : ℝ) (r : ℕ) (ha : 0 < a) (hw : 0 ≤ ω) :
    second (fun s => wave p ω s x) t + stiffness a r (wave p ω t) x = 0 ↔
      ω = freq a r p := by
  rw [wave_time_second,stiffness_spectrum _ _ _ _ _ r ha.ne',← add_mul,mul_eq_zero,
    or_iff_left (wave_ne_zero _ _ _ _),neg_add_eq_zero,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,Complex.ofReal_inj]
  have hf : 0 ≤ freq a r p := Real.sqrt_nonneg _
  constructor
  · intro h
    nlinarith
  · rintro rfl
    rfl

/-- The small parameter is exactly the energy ratio used on the map,
at probe energy ℏp. -/
theorem planck_ratio (G h p : ℝ) (hg : 0 < G) (hh : 0 < h) (hp : 0 < p) :
    G*h*p^2 = (h*p)^2 / (h/G) := by
  have he := Scales.suppression_identity G h 1 (h*p) hg hh one_pos (mul_pos hh hp)
  simp only [one_pow,div_one,mul_one] at he
  rw [← he]
  field_simp

open Helicity
variable {n : ℕ}
abbrev Basis (n : ℕ) := Fin n × Fin 2
abbrev Op (n : ℕ) := Matrix (Basis n) (Basis n) ℂ

/-- Arbitrary finite selection of momenta. Each has both polarizations. -/
def H (p : Fin n → ℝ) (a : ℝ) (r : ℕ) : Op n :=
  diagonal fun x => (freq a r (p x.1) : ℂ)

def evolution (p : Fin n → ℝ) (a : ℝ) (r : ℕ) (t : ℝ) : Op n :=
  diagonal fun x => wave 0 (freq a r (p x.1)) t 0

open scoped ComplexOrder in
theorem positive (p : Fin n → ℝ) (a : ℝ) (r : ℕ) : (H p a r).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _,rfl⟩

theorem unitary (p : Fin n → ℝ) (a : ℝ) (r : ℕ) (t : ℝ) :
    (evolution p a r t)ᴴ * evolution p a r t = 1 := by
  rw [evolution,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply,Complex.star_def]
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_wave,one_pow,Complex.ofReal_one]

theorem group (p : Fin n → ℝ) (a : ℝ) (r : ℕ) (t s : ℝ) :
    evolution p a r (t+s) = evolution p a r t * evolution p a r s := by
  unfold evolution
  rw [diagonal_mul_diagonal]
  congr 1
  funext x
  simp only [wave,← phase_add]
  congr 1
  ring

theorem dynamics (p : Fin n → ℝ) (a : ℝ) (r : ℕ) (ψ : Basis n → ℂ) (t : ℝ) :
    HasDerivAt (fun s => evolution p a r s *ᵥ ψ)
      ((-Complex.I) • (H p a r *ᵥ (evolution p a r t *ᵥ ψ))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [evolution,H,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  exact ((wave_time 0 (freq a r (p i.1)) t 0).mul_const (ψ i)).congr_deriv (by ring)

def tensor : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := ![gravitonPlus,gravitonMinus]

theorem polarizations (p : Fin n → ℝ) (a : ℝ) (r : ℕ) (k : Fin n) (θ : ℝ) :
    LinearIndependent ℂ tensor ∧
    ∀ j, H p a r *ᵥ Pi.single (k,j) 1 = (freq a r (p k) : ℂ) • Pi.single (k,j) 1 ∧
      act2 (Wigner.rotZ θ) (tensor j) =
        Complex.exp ((if j = 0 then -2 else 2) * θ * Complex.I) • tensor j := by
  refine ⟨graviton_independent,fun j => ⟨?_,?_⟩⟩
  · funext i
    by_cases hi : i = (k,j) <;> simp [H,mulVec_diagonal,hi]
  · obtain ⟨ha,hb,_⟩ := graviton_states θ
    fin_cases j <;> simp [tensor,ha,hb,neg_mul]

end
end FromAxioms.PlanckModes
