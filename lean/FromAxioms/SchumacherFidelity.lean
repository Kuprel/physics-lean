import FromAxioms.ChoiRank

/-!
# Entanglement fidelity through a quantum memory

Use the Choi quadratic form on the vectorized density matrix. This
depends only on the channel. Factoring the Choi matrix gives the usual
Kraus trace formula. Diagonal readout bounds the entanglement fidelity
and has total success weight at most the dimension of the memory.
-/

namespace FromAxioms.Schumacher
noncomputable section
open Matrix Shannon QuantumChannels QuantumCode Filter Topology
variable {D K I J : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
  [Fintype I] [Fintype J]

def vec (ρ : Matrix D D ℂ) (i : D × D) := ρ i.2 i.1

def fidelity (ρ : Matrix D D ℂ) (Φ : Choi.Map D D) : ℝ :=
  (star (vec ρ) ⬝ᵥ (Choi.matrix Φ *ᵥ vec ρ)).re

def cascade (E : I → Matrix K D ℂ) (R : J → Matrix D K ℂ) (a : J × I) :=
  R a.1 * E a.2

omit [DecidableEq K] [DecidableEq D] in
theorem compose (E : I → Matrix K D ℂ) (R : J → Matrix D K ℂ) :
    (operation R).comp (operation E) = operation (cascade E R) := by
  apply LinearMap.ext
  intro X
  change evolve R (evolve E X) = evolve (cascade E R) X
  simp only [evolve,cascade,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,Matrix.mul_assoc]

theorem kraus_fidelity {ρ : Matrix D D ℂ} (hρ : ρ.IsHermitian)
    (A : I → Matrix D D ℂ) :
    fidelity ρ (operation A) = ∑ i, ‖(ρ * A i).trace‖^2 := by
  have hvec (i : I) : ((Choi.columns A)ᴴ *ᵥ vec ρ) i = star (ρ * A i).trace := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,conjTranspose_apply,Choi.columns,
      of_apply,vec,Matrix.trace,diag_apply,Matrix.mul_apply,star_sum,star_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hρ.apply]
  have hv := Matrix.star_mulVec (Choi.columns A)ᴴ (vec ρ)
  rw [conjTranspose_conjTranspose] at hv
  rw [fidelity,Choi.factor,← Matrix.mulVec_mulVec, dotProduct_mulVec,
    ← hv]
  simp only [dotProduct,Pi.star_apply,hvec,star_star]
  simp only [Complex.re_sum,
    Complex.sq_norm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

omit [Fintype D] [DecidableEq K] in
theorem column {E : I → Matrix K D ℂ} (he : ∑ i, (E i)ᴴ * E i = 1) (x : D) :
    ∑ i, ∑ k, ‖E i k x‖^2 = 1 := by
  have h := congrArg (fun M : Matrix D D ℂ => (M x x).re) he
  have heq (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simpa only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,one_apply_eq,
    Complex.re_sum,Complex.one_re,heq] using h

theorem together {E : I → Matrix K D ℂ} {R : J → Matrix D K ℂ}
    (he : ∑ i, (E i)ᴴ * E i = 1) (hr : ∑ j, (R j)ᴴ * R j = 1) :
    ∑ a, (cascade E R a)ᴴ * cascade E R a = 1 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have h (i : I) : ∑ j, (R j * E i)ᴴ * (R j * E i) = (E i)ᴴ * E i := by
    conv_rhs => rw [← Matrix.one_mul (E i),Matrix.conjTranspose_mul,conjTranspose_one,
      Matrix.mul_one,← hr]
    simp only [conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  simp only [cascade,h,he]

def success (A : I → Matrix D D ℂ) (x : D) := ∑ i, ‖A i x x‖^2

theorem success_le {A : I → Matrix D D ℂ} (ha : ∑ i, (A i)ᴴ * A i = 1) (x : D) :
    success A x ≤ 1 := by
  rw [← column ha x]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
    (f := fun y => ‖A i y x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

omit [Fintype D] [DecidableEq K] in
theorem row_bound {E : I → Matrix K D ℂ} (he : ∑ i, (E i)ᴴ * E i = 1)
    (R : Matrix D K ℂ) (x : D) :
    ∑ i, ‖(R * E i) x x‖^2 ≤ ∑ k, ‖R x k‖^2 := by
  calc
    _ ≤ ∑ i, (∑ k, ‖R x k‖^2) * ∑ k, ‖E i k x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => ‖R x k‖) (fun k => ‖E i k x‖))
      exact pow_le_pow_left₀ (norm_nonneg _) (by
        simpa only [norm_mul] using norm_sum_le Finset.univ (fun k => R x k * E i k x)) 2
    _ = _ := by rw [← Finset.mul_sum,column he,mul_one]

theorem memory_dimension {E : I → Matrix K D ℂ} {R : J → Matrix D K ℂ}
    (he : ∑ i, (E i)ᴴ * E i = 1) (hr : ∑ j, (R j)ᴴ * R j = 1) :
    ∑ x, success (cascade E R) x ≤ Fintype.card K := by
  simp only [success,cascade,Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum
    (fun j _ => row_bound he (R j) x))) ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := D) (α := K)]
  rw [Finset.sum_comm]
  simp [column hr]


omit [DecidableEq D] in
theorem weighted {p : D → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (z : D → ℂ) :
    ‖∑ x, (p x : ℂ) * z x‖^2 ≤ ∑ x, p x * ‖z x‖^2 := by
  let m := ∑ x, p x * ‖z x‖
  have hn : ‖∑ x, (p x : ℂ) * z x‖ ≤ m := by
    simpa only [m,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _)]
      using norm_sum_le Finset.univ (fun x => (p x : ℂ) * z x)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have ht := Finset.sum_nonneg (s := Finset.univ)
    (fun x _ => mul_nonneg (hp x) (sq_nonneg (‖z x‖ - m)))
  have h (x : D) : p x * (‖z x‖ - m)^2 =
      p x * ‖z x‖^2 - p x * ‖z x‖ * (2*m) + p x * m^2 := by ring
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hs] at ht
  change 0 ≤ (∑ x, p x * ‖z x‖^2) - m * (2*m) + 1 * m^2 at ht
  linarith

def spectrum (p : D → ℝ) : Matrix D D ℂ := diagonal fun x => (p x : ℂ)

theorem fidelity_le_success {p : D → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (A : I → Matrix D D ℂ) :
    ∑ i, ‖(spectrum p * A i).trace‖^2 ≤ ∑ x, p x * success A x := by
  simp only [spectrum,Matrix.trace,diag_apply,diagonal_mul,success,Finset.mul_sum]
  rw [Finset.sum_comm (γ := D)]
  exact Finset.sum_le_sum fun i _ => weighted hp hs (fun x => A i x x)

theorem bottleneck {p : D → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {E : I → Matrix K D ℂ} {R : J → Matrix D K ℂ}
    (he : ∑ i, (E i)ᴴ * E i = 1) (hr : ∑ j, (R j)ᴴ * R j = 1)
    (T : Finset D) {b : ℝ} (hb : 0 ≤ b) (ht : ∀ x ∈ T, p x ≤ b) :
    ∑ a, ‖(spectrum p * cascade E R a).trace‖^2 ≤
      (∑ x ∈ Tᶜ, p x) + b * Fintype.card K := by
  let q := success (cascade E R)
  have hq (x : D) : 0 ≤ q x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine (fidelity_le_success hp hs _).trans ?_
  rw [← Finset.sum_add_sum_compl T, add_comm]
  apply add_le_add
  · exact Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (hp _) (success_le (together he hr) x)
  · calc
      _ ≤ ∑ x ∈ T, b * q x :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (ht x hx) (hq x)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((Finset.sum_le_univ_sum_of_nonneg hq).trans (memory_dimension he hr)) hb


/-- Operational definition. Both directions of the code are CPTP.
The only system passed from encoder to decoder has basis `K`. -/
def through (ρ : Matrix D D ℂ) (K : Type) [Fintype K] [DecidableEq K] (f : ℝ) : Prop :=
  ∃ (E : Choi.Map D K) (R : Choi.Map K D),
    IsChannel E ∧ IsChannel R ∧ fidelity ρ (R.comp E) = f

theorem through_iff {ρ : Matrix D D ℂ} (hρ : ρ.IsHermitian) (f : ℝ) :
    through ρ K f ↔ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (E : I → Matrix K D ℂ) (R : J → Matrix D K ℂ), (∑ i, (E i)ᴴ * E i = 1) ∧
        (∑ j, (R j)ᴴ * R j = 1) ∧ ∑ a, ‖(ρ * cascade E R a).trace‖^2 = f := by
  constructor
  · rintro ⟨E,R,he,hr,rfl⟩
    obtain ⟨A,ha,he'⟩ := he.kraus
    obtain ⟨B,hb,hr'⟩ := hr.kraus
    refine ⟨_,_,inferInstance,inferInstance,A,B,ha,hb,?_⟩
    have ea : E = operation A := LinearMap.ext he'
    have rb : R = operation B := LinearMap.ext hr'
    rw [ea,rb,compose,kraus_fidelity hρ]
  · rintro ⟨I,J,hI,hJ,E,R,he,hr,rfl⟩
    exact ⟨operation E,operation R,channel he,channel hr,by rw [compose,kraus_fidelity hρ]⟩

theorem rotate {U ρ σ : Matrix D D ℂ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hs : σ = Uᴴ * ρ * U)
    {f : ℝ} (ht : through ρ K f) : through σ K f := by
  obtain ⟨I,J,hI,hJ,E,R,he,hr,rfl⟩ := (through_iff hρ _).mp ht
  apply (through_iff hσ _).mpr
  refine ⟨I,J,hI,hJ,fun i => E i * U,fun j => Uᴴ * R j,?_,?_,?_⟩
  · calc
      _ = Uᴴ * (∑ i, (E i)ᴴ * E i) * U := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [he,Matrix.mul_one,hu]
  · simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ,hv,Matrix.one_mul] using hr
  · apply Finset.sum_congr rfl
    intro a _
    have h : (σ * (Uᴴ * R a.1 * (E a.2 * U))).trace = (ρ * cascade E R a).trace := by
      rw [hs]
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,hv,Matrix.one_mul]
      rw [trace_mul_comm Uᴴ]
      simp only [Matrix.mul_assoc,hv,Matrix.mul_one,cascade]
    rw [cascade,h]

theorem rotate_iff {U ρ σ : Matrix D D ℂ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hs : ρ = U * σ * Uᴴ)
    (f : ℝ) : through ρ K f ↔ through σ K f := by
  constructor
  · exact rotate hu hv hρ hσ (by rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,
      Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one])
  · exact rotate (U := Uᴴ) (by rw [conjTranspose_conjTranspose,hv])
      (by rw [conjTranspose_conjTranspose,hu]) hσ hρ (by rw [conjTranspose_conjTranspose,hs])


end
end FromAxioms.Schumacher
