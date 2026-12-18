import math.Spin

/-!
# The rotation Casimir on an irreducible highest-weight space
-/
namespace Theory.PauliLubanski
open Complex
noncomputable section

variable {R : Type*} [Ring R] [Algebra ℂ R]

def casimir (x y z : R) := x*x + y*y + z*z

theorem comm_aux {x y z : R}
    (hxy : x*y-y*x = I • z) (hzx : z*x-x*z = I • y) :
    x * casimir x y z = casimir x y z * x := by
  have he : x * casimir x y z - casimir x y z * x =
      (x*y-y*x)*y + y*(x*y-y*x) - (z*x-x*z)*z - z*(z*x-x*z) := by
    unfold casimir
    noncomm_ring
  rw [hxy,hzx,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm] at he
  apply sub_eq_zero.mp
  rw [he]
  abel

omit [Algebra ℂ R] in
theorem cyclic (x y z : R) : casimir x y z = casimir y z x := by
  unfold casimir
  abel

theorem factor {x y z : R} (hxy : x*y-y*x = I • z) :
    casimir x y z = (x-I • y)*(x+I • y) + z + z*z := by
  have he : (x-I • y)*(x+I • y) = x*x + y*y + I • (x*y-y*x) := by
    simp only [sub_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    match_scalars <;> norm_num
  rw [he,hxy,smul_smul,I_mul_I,neg_one_smul,casimir]
  abel

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Irreducible rotation generators with highest weight s. No Casimir
value or dimension formula enters the hypotheses. -/
structure SpinSpace (x y z : Module.End ℂ V) (s : ℝ) : Prop where
  xy : x*y - y*x = I • z
  yz : y*z - z*y = I • x
  zx : z*x - x*z = I • y
  highest : ∃ v : V, v ≠ 0 ∧ z v = (s:ℂ) • v ∧ (x + I • y) v = 0
  irreducible : ∀ S : Submodule ℂ V, (∀ v ∈ S, x v ∈ S) →
    (∀ v ∈ S, y v ∈ S) → (∀ v ∈ S, z v ∈ S) → S = ⊥ ∨ S = ⊤

variable {x y z : Module.End ℂ V} {s : ℝ}

theorem SpinSpace.quantized [FiniteDimensional ℂ V] (h : SpinSpace x y z s) :
    ∃ n : ℕ, 2*s = n := by
  obtain ⟨v,hv,he,h0⟩ := h.highest
  obtain ⟨n,hn⟩ := Spin.spin_is_half_integer x y z h.xy h.yz h.zx v hv s he h0
  exact ⟨n,by exact_mod_cast hn⟩

theorem SpinSpace.square (h : SpinSpace x y z s) :
    casimir x y z = ((s:ℂ)*(s+1)) • 1 := by
  obtain ⟨v,hv,he,h0⟩ := h.highest
  let C := casimir x y z
  let c := (s:ℂ)*(s+1)
  let W := LinearMap.ker (C - c • (1 : Module.End ℂ V))
  have test (u : V) : u ∈ W ↔ C u = c • u := by
    unfold W
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,sub_eq_zero]
  have htop : v ∈ W := by
    rw [test]
    unfold C c
    rw [factor h.xy,LinearMap.add_apply,LinearMap.add_apply,Module.End.mul_apply,h0,map_zero,
      zero_add,Module.End.mul_apply,he,map_smul,he]
    module
  have stable (T : Module.End ℂ V) (ht : T*C = C*T) : ∀ u ∈ W, T u ∈ W := by
    intro u hu
    rw [test,← Module.End.mul_apply,← ht,Module.End.mul_apply,(test u).mp hu,map_smul]
  have hy : y*C = C*y := by rw [show C = casimir y z x from cyclic _ _ _]; exact comm_aux h.yz h.xy
  have hz : z*C = C*z := by rw [show C = casimir z x y from (cyclic _ _ _).symm]; exact comm_aux h.zx h.yz
  rcases h.irreducible W (stable x (comm_aux h.xy h.zx)) (stable y hy) (stable z hz) with hn|hn
  · exact (hv ((Submodule.mem_bot ℂ).mp (hn ▸ htop))).elim
  apply LinearMap.ext
  intro u
  exact (test u).mp (by rw [hn]; trivial)

end
end Theory.PauliLubanski
