import FromAxioms.PremiseLinks
import FromAxioms.Evolution
import FromAxioms.Thermal

/-!
# How much space is needed to hide information from radiation?

For N input states and a fixed faithful radiation state on r levels, a
channel that erases all input dependence, including the off-diagonal
matrix units, needs at least N r unobserved levels. The converse is an
explicit isometry. The condition describes the entire radiation channel.
Separate thermal marginals give a weaker condition. This finite result
does not assume that black-hole evaporation implements the channel.
-/
namespace FromAxioms.RadiationChannel
open Matrix Thermal
noncomputable section

variable {N r b : ℕ}
abbrev Encoder (N r b : ℕ) := Matrix (Fin r × Fin b) (Fin N) ℂ

/-- Matrix entries of the channel on the matrix units. -/
def Erases (V : Encoder N r b) (p : Fin r → ℝ) :=
  ∀ i j a c, (∑ t, V (a,t) i * star (V (c,t) j)) =
    if i = j ∧ a = c then (p a : ℂ) else 0

theorem isometry {V : Encoder N r b} {p : Fin r → ℝ} (h : Erases V p)
    (ht : ∑ a, p a = 1) : Vᴴ * V = 1 := by
  ext i j
  rw [mul_apply,Fintype.sum_prod_type]
  simp only [conjTranspose_apply]
  have he (a : Fin r) : (∑ t, star (V (a,t) i) * V (a,t) j) =
      if j = i then (p a : ℂ) else 0 := by
    simpa only [mul_comm, and_true,eq_self] using h j i a a
  simp_rw [he]
  by_cases hi : i = j
  · subst i
    simpa using congrArg Complex.ofReal ht
  · simp [hi,Ne.symm hi]

private theorem full_rank {I : Type} [Fintype I] [DecidableEq I] (q : I → ℂ)
    (hp : ∀ i, q i ≠ 0) : (diagonal q).rank = Fintype.card I := by
  have hq : diagonal q * diagonal (fun x => (q x)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    have hh : (fun x => q x * (q x)⁻¹) = fun _ => (1:ℂ) := by
      funext x
      exact mul_inv_cancel₀ (hp x)
    rw [hh,diagonal_one]
  have hc := rank_mul_le_left (diagonal q) (diagonal (fun x => (q x)⁻¹))
  rw [hq,rank_one] at hc
  exact le_antisymm (diagonal q).rank_le_card_width hc

theorem capacity {V : Encoder N r b} {p : Fin r → ℝ} (h : Erases V p)
    (hp : ∀ a, p a ≠ 0) : N * r ≤ b := by
  let U : Matrix (Fin N × Fin r) (Fin b) ℂ := .of fun x t => V (x.2,t) x.1
  let q := fun x : Fin N × Fin r => (p x.2 : ℂ)
  have gram : U * Uᴴ = diagonal q := by
    ext x y
    rcases x with ⟨i,a⟩
    rcases y with ⟨j,c⟩
    simpa only [mul_apply,conjTranspose_apply,U,of_apply,diagonal_apply,Prod.mk.injEq,q]
      using h i j a c
  have hc := (rank_mul_le_left U Uᴴ).trans U.rank_le_card_width
  rw [gram,full_rank q (fun x => Complex.ofReal_ne_zero.mpr (hp x.2))] at hc
  simpa [Fintype.card_prod] using hc

theorem construct (p : Fin r → ℝ) (hp : ∀ a, 0 ≤ p a) (bound : N * r ≤ b) :
    ∃ V : Encoder N r b, Erases V p := by
  let f : Fin N × Fin r ↪ Fin b := (finProdFinEquiv (m := N) (n := r)).toEmbedding.trans
    (Fin.castLEEmb bound)
  let x := fun a => (Real.sqrt (p a) : ℂ)
  let V : Encoder N r b := .of fun t i => if t.2 = f (i,t.1) then x t.1 else 0
  refine ⟨V,?_⟩
  intro i j a c
  rw [Finset.sum_eq_single (f (i,a))]
  · by_cases he : i = j ∧ a = c
    · rcases he with ⟨rfl,rfl⟩
      simp [V,x,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (hp a)]
    · have hh : f (i,a) ≠ f (j,c) := fun h => he (Prod.mk.injEq .. |>.mp (f.injective h))
      simp [V,he,hh]
  · intro t _ ht
    simp [V,ht]
  · simp

theorem exact_cost (N b : ℕ) {p : Fin r → ℝ} (hp : ∀ a, 0 < p a) (ht : ∑ a, p a = 1) :
    (∃ V : Encoder N r b, Vᴴ * V = 1 ∧ Erases V p) ↔ N * r ≤ b := by
  constructor
  · rintro ⟨_,_,h⟩
    exact capacity h (fun a => (hp a).ne')
  · intro h
    obtain ⟨V,hv⟩ := construct p (fun a => (hp a).le) h
    exact ⟨V,isometry hv ht,hv⟩

theorem thermal_rank [Nonempty (Fin N)] (E : Fin N → ℝ) (T : ℝ) :
    (density E 1 T).rank = N := by
  rw [density,full_rank _ (fun i => Complex.ofReal_ne_zero.mpr (gibbs_pos E 1 T i).ne'),
    Fintype.card_fin]

/-- A single pure input cannot give the full thermal state by closed
evolution. In fact this holds for every single linear propagator. -/
theorem pure_to_thermal_impossible (h : 1 < N) (E : Fin N → ℝ) (T : ℝ)
    (U : Matrix (Fin N) (Fin N) ℂ) (ψ : Fin N → ℂ) :
    U * vecMulVec ψ (star ψ) * Uᴴ ≠ density E 1 T := by
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  intro he
  have hc := (rank_mul_le_left (U * vecMulVec ψ (star ψ)) Uᴴ).trans
    ((rank_mul_le_right U _).trans (rank_vecMulVec_le ψ (star ψ)))
  rw [he,thermal_rank] at hc
  exact (not_le.mpr h) hc

open Unruh Real

/-- Use the actual KMS reading in the channel, and the Schwarzschild area
law for the remaining entropy budget. The dimension budget on the
unobserved subsystem is a separate physical assumption. -/
theorem area_obstruction [Nonempty (Fin r)] (E : Fin r → ℝ)
    (V : Encoder N r b) (hn : 0 < N) (hr : 0 < r)
    (G h M a : ℝ) (hg : 0 < G) (hh : 0 < h) (hm : 0 < M) (ha : a ≠ 0)
    (W : ℂ → ℂ) (hw : PremiseLinks.EmptyToFallers 1 a (surfaceGravity 1 (2*G*M/1^2)) W)
    (erase : Erases V (gibbs E 1 (kmsTemperature h 1
      (2 * π * 1 / surfaceGravity 1 (2 * G * M / 1 ^ 2)))))
    (budget : log b ≤ Scales.entropy G h 1 1 M) :
    Erases V (gibbs E 1 (Scales.temperature G h 1 1 M)) ∧
      log N + log r ≤ Scales.area G 1 M / (4 * (G*h)) := by
  have ht := (PremiseLinks.hawking_from_state G h 1 1 M a hg one_pos one_pos hm ha W hw).2.2
  rw [ht] at erase
  refine ⟨erase,?_⟩
  have hb := capacity erase (fun i => (gibbs_pos _ _ _ i).ne')
  have hl := Real.log_le_log (show 0 < (N : ℝ) * (r : ℝ) by positivity)
    (show (N : ℝ) * r ≤ b by exact_mod_cast hb)
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  rw [Scales.entropy_eq_area_law _ _ _ _ _ hg hh one_pos] at budget
  simpa using hl.trans budget

/-- No loss of distinctions under closed time evolution, even when
described by two times instead of a one-parameter group. -/
theorem reversible (U : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (compose : ∀ s t u, U t u * U s t = U s u)
    (shift : ∀ s t a, U (s+a) (t+a) = U s t) (init : U 0 0 = 1)
    (t : ℝ) :
    Function.Injective (fun ρ : Matrix (Fin N) (Fin N) ℂ =>
      U 0 t * ρ * (U 0 t)ᴴ) := by
  have h := (Evolution.group_law U compose shift (-t) t).symm
  rw [neg_add_cancel,init] at h
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_one] at h'
  intro ρ σ he
  have hx := congrArg (fun X => U 0 (-t) * X * (U 0 (-t))ᴴ) he
  dsimp only at hx
  simp only [← Matrix.mul_assoc,h,one_mul] at hx
  rw [Matrix.mul_assoc ρ,Matrix.mul_assoc σ,h',mul_one,mul_one] at hx
  exact hx

/-- In particular, if two distinct inputs give the same final Gibbs
state, that radiation alone cannot be the full closed system. -/
theorem no_complete_erasure (U : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (compose : ∀ s t u, U t u * U s t = U s u)
    (shift : ∀ s t a, U (s+a) (t+a) = U s t) (init : U 0 0 = 1)
    (t : ℝ) {ρ σ : Matrix (Fin N) (Fin N) ℂ} (hne : ρ ≠ σ) (E : Fin N → ℝ) (T : ℝ)
    (hρ : U 0 t * ρ * (U 0 t)ᴴ = density E 1 T) :
    U 0 t * σ * (U 0 t)ᴴ ≠ density E 1 T := by
  intro hσ
  exact hne (reversible U compose shift init t (hρ.trans hσ.symm))

end
end FromAxioms.RadiationChannel
