import math.DropletHamiltonian
import math.CompletedFock

/-!
# The vacuum amplitude is fixed in every canonical realization

All unbounded-operator identities are on an invariant algebraic domain
embedded in an inner product space. We impose the usual quantization
rule on the two real coordinates and the positive-energy convention.
The complex moment coefficient is x + i y in the chosen orientation.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Complex
open scoped InnerProductSpace

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def lower (X Y : Module.End ℂ V) := X + I • Y
def raise (X Y : Module.End ℂ V) := X - I • Y

def ordered (N q : ℕ) (X Y : Module.End ℂ V) :=
  (excess N q 1 0:ℂ) • (raise X Y * lower X Y)

structure Canonical (N q : ℕ) (j : V →ₗ[ℂ] H) (Ω : V) (X Y : Module.End ℂ V) : Prop where
  unit : ‖j Ω‖ = 1
  annihilate : lower X Y Ω = 0
  adjoint : ∀ u v, ⟪j (raise X Y u), j v⟫_ℂ = ⟪j u, j (lower X Y v)⟫_ℂ
  quantize : X * Y - Y * X = (I * planck N * poisson N q) • (1 : Module.End ℂ V)

variable {N q : ℕ} {j : V →ₗ[ℂ] H} {Ω : V} {X Y : Module.End ℂ V}

theorem Canonical.commutator (h : Canonical N q j Ω X Y) (hn : 0 < N) (hq : 0 < q) :
    lower X Y * raise X Y - raise X Y * lower X Y =
      ((q:ℂ)/(N:ℂ)^2) • (1 : Module.End ℂ V) := by
  have a := QuantumField.commutator_of_combinations X Y X Y 1 I 1 (-I)
  rw [one_smul,neg_smul,← sub_eq_add_neg] at a
  rw [lower,raise,a,h.quantize,sub_self,sub_self,smul_zero,smul_zero,zero_add,add_zero,
    smul_smul,smul_smul,← sub_smul,bracket hn hq,planck]
  congr 1
  push_cast
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem Canonical.action (h : Canonical N q j Ω X Y) (hn : 0 < N) (hq : 0 < q) :
    lower X Y (raise X Y Ω) = ((q:ℂ)/(N:ℂ)^2) • Ω := by
  have t := DFunLike.congr_fun (h.commutator hn hq) Ω
  simpa only [LinearMap.sub_apply,Module.End.mul_apply,h.annihilate,map_zero,sub_zero,
    LinearMap.smul_apply,Module.End.one_apply] using t

theorem Canonical.vacuum_scale (h : Canonical N q j Ω X Y) (hn : 0 < N) (hq : 0 < q) :
    ‖j (raise X Y Ω)‖ = Real.sqrt q / N := by
  have d := h.adjoint Ω (raise X Y Ω)
  rw [h.action hn hq,map_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,h.unit] at d
  change (‖j (raise X Y Ω)‖:ℂ)^2 = (q:ℂ)/(N:ℂ)^2 * ((1:ℝ):ℂ)^2 at d
  simp only [Complex.ofReal_one,one_pow,mul_one] at d
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply Complex.ofReal_injective
  push_cast
  exact d

theorem Canonical.light_energy (h : Canonical N q j Ω X Y) (hn : 0 < N) (hq : 0 < q) :
    ordered N q X Y (raise X Y Ω) = (q:ℂ) • raise X Y Ω := by
  rw [ordered,LinearMap.smul_apply,Module.End.mul_apply,h.action hn hq,map_smul,smul_smul,
    hamiltonian hn hq]
  congr 1
  push_cast
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

end
end Theory.Droplet.Edge
