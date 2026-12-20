import math.SqueezeLadder

/-!
# Strong evolution starting in the vacuum

The pulse multiplies the raising operator and its negative conjugate
multiplies the lowering operator. The state is required to lie in both
domains at every time. The graph equations imply uniqueness even among
solutions for which no series representation was specified.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open DiskVectors
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Evolves (A B : Submodule ℂ (H × H)) (j : ℝ → ℂ) (ψ : ℝ → H) : Prop :=
  ∀ t, ∃ x y, (ψ t,x) ∈ A ∧ (ψ t,y) ∈ B ∧
    HasDerivAt ψ (j t • x - conj (j t) • y) t

variable {A B : Submodule ℂ (H × H)} {e : ℕ → H} {d : ℕ}
  {j : ℝ → ℂ} {ψ φ : ℝ → H} {a : ℝ}

theorem Evolves.sub (h : Evolves A B j ψ) (g : Evolves A B j φ) :
    Evolves A B j (ψ - φ) := by
  intro t
  obtain ⟨x,y,hx,hy,h'⟩ := h t
  obtain ⟨w,z,hw,hz,g'⟩ := g t
  exact ⟨x-w, y-z, A.sub_mem hx hw, B.sub_mem hy hz, (h'.sub g').congr_deriv (by module)⟩

theorem Evolves.norm (h : Evolves A B j ψ) (p : Adjoints A B) (t a : ℝ) :
    ‖ψ t‖ = ‖ψ a‖ := by
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪ψ r,ψ r⟫_ℂ) 0 s := by
    obtain ⟨x,y,hx,hy,g⟩ := h s
    have eq : ⟪y,ψ s⟫_ℂ = ⟪ψ s,x⟫_ℂ := by
      rw [← inner_conj_symm, ← p.pair hx hy, inner_conj_symm]
    apply (g.inner ℂ g).congr_deriv
    simp only [inner_sub_left, inner_sub_right, inner_smul_right, inner_smul_left, p.pair hx hy,
      eq, starRingEnd_self_apply]
    ring
  have m := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t a
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at m
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast m)

theorem Evolves.unique (h : Evolves A B j ψ) (g : Evolves A B j φ)
    (p : Adjoints A B) (hi : ψ a = φ a) : ψ = φ := by
  funext t
  apply sub_eq_zero.mp
  have e := (h.sub g).norm p t a
  simpa only [Pi.sub_apply, hi, sub_self, norm_zero, norm_eq_zero] using e

def state (d : ℕ) (e : ℕ → H) (j : ℝ → ℂ) (a t : ℝ) : H :=
  factor d j a t • vec e (disk j a t)

theorem state_initial (d : ℕ) (e : ℕ → H) (a : ℝ) (hj : Continuous j) :
    state d e j a a = e 0 := by rw [state, factor_initial, disk_initial a hj, zero, one_smul]

variable [CompleteSpace H]

theorem Ladder.evolves (h : Ladder A B d e) (hj : Continuous j) (a : ℝ) :
    Evolves A B j (state d e j a) := by
  intro t
  have hz := disk_lt a hj t
  refine ⟨_, _, A.smul_mem (factor d j a t) (h.create hz),
    B.smul_mem (factor d j a t) (h.lower hz), ?_⟩
  have der := (factor_rate a hj d t).smul ((h.ratio.deriv hz).scomp t (disk_rate a hj t))
  apply der.congr_deriv
  simp only [Function.comp_apply]
  module

theorem Ladder.solve (h : Ladder A B d e) (hj : Continuous j) (a : ℝ) :
    ∃! ψ : ℝ → H, ψ a = e 0 ∧ Evolves A B j ψ :=
  ⟨state d e j a, ⟨state_initial _ _ a hj, h.evolves hj a⟩,
    fun _ g => g.2.unique (h.evolves hj a) h.toAdjoints
      (g.1.trans (state_initial d e a hj).symm)⟩

theorem Ladder.amplitude (h : Ladder A B d e) (hj : Continuous j)
    (hi : ψ a = e 0) (g : Evolves A B j ψ) (t : ℝ) :
    ⟪e 0,ψ t⟫_ℂ = factor d j a t := by
  rw [g.unique (h.evolves hj a) h.toAdjoints (hi.trans (state_initial d e a hj).symm),
    state, inner_smul_right, h.overlap (disk_lt a hj t), mul_one]

end
end Theory.Squeezing
