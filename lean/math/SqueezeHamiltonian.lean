import math.SqueezeRotation

/-!
# A time-dependent quadratic Hamiltonian

We solve the strong Schrödinger equation for
H₀ + J(t)A + conjugate(J(t))B on an initial vacuum,
with A, B and H₀ taken on their actual domains. Uniqueness uses only
symmetry there and does not assert self-adjointness of the sum.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open DiskVectors Stone Complex
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Driven (F : Flow H) (A B : Submodule ℂ (H × H)) (J : ℝ → ℂ) (ψ : ℝ → H) : Prop :=
  ∀ t, ∃ u x y, (ψ t,u) ∈ (generator F).graph ∧ (ψ t,x) ∈ A ∧ (ψ t,y) ∈ B ∧
    HasDerivAt ψ (-I • (u + J t • x + conj (J t) • y)) t

variable {F : Flow H} {A B : Submodule ℂ (H × H)} {e : ℕ → H} {d : ℕ}
  {J : ℝ → ℂ} {ψ φ : ℝ → H} {a : ℝ}

theorem Driven.sub (h : Driven F A B J ψ) (g : Driven F A B J φ) :
    Driven F A B J (ψ - φ) := by
  intro t
  obtain ⟨u,x,y,hu,hx,hy,h'⟩ := h t
  obtain ⟨v,w,z,hv,hw,hz,g'⟩ := g t
  exact ⟨u-v, x-w, y-z, (generator F).graph.sub_mem hu hv, A.sub_mem hx hw, B.sub_mem hy hz,
    (h'.sub g').congr_deriv (by module)⟩

theorem Driven.norm (h : Driven F A B J ψ) (p : Adjoints A B) (t a : ℝ) :
    ‖ψ t‖ = ‖ψ a‖ := by
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪ψ r,ψ r⟫_ℂ) 0 s := by
    obtain ⟨u,x,y,hu,hx,hy,g⟩ := h s
    have eq : ⟪y,ψ s⟫_ℂ = ⟪ψ s,x⟫_ℂ := by
      rw [← inner_conj_symm, ← p.pair hx hy, inner_conj_symm]
    have eu : ⟪u,ψ s⟫_ℂ = ⟪ψ s,u⟫_ℂ := by
      obtain ⟨w,hw,hw'⟩ := (generator F).mem_graph_iff.mp hu
      change w.val = ψ s at hw
      change generator F w = u at hw'
      rw [← hw, ← hw']
      exact symmetric F w w
    apply (g.inner ℂ g).congr_deriv
    simp only [inner_add_left, inner_add_right, inner_smul_right, inner_smul_left, p.pair hx hy,
      eq, eu, starRingEnd_self_apply, map_neg, conj_I, neg_neg]
    ring
  have m := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t a
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at m
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast m)

theorem Driven.unique (h : Driven F A B J ψ) (g : Driven F A B J φ)
    (p : Adjoints A B) (hi : ψ a = φ a) : ψ = φ := by
  funext t
  apply sub_eq_zero.mp
  have m := (h.sub g).norm p t a
  simpa only [Pi.sub_apply, hi, sub_self, norm_zero, norm_eq_zero] using m

theorem Driven.vacuum (h : Driven F A B J ψ) {Ω : H} (hΩ : (Ω,0) ∈ (generator F).graph)
    (t : ℝ) (hoff : J t = 0) : HasDerivAt (fun r => ⟪Ω,ψ r⟫_ℂ) 0 t := by
  obtain ⟨u,x,y,hu,_,_,g⟩ := h t
  have eq : ⟪Ω,u⟫_ℂ = 0 := by
    obtain ⟨w,hw,hw'⟩ := (generator F).mem_graph_iff.mp hu
    obtain ⟨v,hv,hv'⟩ := (generator F).mem_graph_iff.mp hΩ
    change generator F w = u at hw'
    change v.val = Ω at hv
    change generator F v = 0 at hv'
    rw [← hw', ← hv, ← symmetric F v w, hv', inner_zero_left]
  apply ((hasDerivAt_const t Ω).inner ℂ g).congr_deriv
  simp [hoff, inner_smul_right, eq]

def wave (d : ℕ) (e : ℕ → H) (J : ℝ → ℂ) (a t : ℝ) : H :=
  factor d (interaction J) a t • vec e (coord J a t)

theorem wave_initial (d : ℕ) (e : ℕ → H) (a : ℝ) (hJ : Continuous J) :
    wave d e J a a = e 0 := by
  rw [wave, factor_initial, coord, disk_initial a (interaction_cont hJ), mul_zero, zero, one_smul]

variable [CompleteSpace H]

theorem Ladder.driven (h : Ladder A B d e) (s : Spacing F e) (hJ : Continuous J) (a : ℝ) :
    Driven F A B J (wave d e J a) := by
  intro t
  have hz := coord_lt hJ a t
  let c := factor d (interaction J) a t
  refine ⟨_, _, _, (generator F).graph.smul_mem c (s.energy h.ratio hz),
    A.smul_mem c (h.create hz), B.smul_mem c (h.lower hz), ?_⟩
  have der := (prefactor_rate hJ d a t).smul ((h.ratio.deriv hz).scomp t (coord_rate hJ a t))
  apply der.congr_deriv
  simp only [Function.comp_apply, c]
  module

theorem Ladder.schrodinger (h : Ladder A B d e) (s : Spacing F e) (hJ : Continuous J) (a : ℝ) :
    ∃! ψ : ℝ → H, ψ a = e 0 ∧ Driven F A B J ψ :=
  ⟨wave d e J a, ⟨wave_initial _ _ a hJ, h.driven s hJ a⟩,
    fun _ g => g.2.unique (h.driven s hJ a) h.toAdjoints
      (g.1.trans (wave_initial d e a hJ).symm)⟩

theorem Ladder.response (h : Ladder A B d e) (s : Spacing F e) (hJ : Continuous J)
    (hi : ψ a = e 0) (g : Driven F A B J ψ) (t : ℝ) :
    ⟪e 0,ψ t⟫_ℂ = factor d (interaction J) a t := by
  rw [g.unique (h.driven s hJ a) h.toAdjoints (hi.trans (wave_initial d e a hJ).symm),
    wave, inner_smul_right, h.overlap (coord_lt hJ a t), mul_one]

theorem Ladder.rest (h : Ladder A B d e) (s : Spacing F e) :
    (e 0,0) ∈ (generator F).graph := by
  simpa only [DiskVectors.zero, mul_zero, zero_smul] using
    s.energy h.ratio (z := 0) (by simp)

end
end Theory.Squeezing
