import FromAxioms.GravitySign

/-!
# Which spin-two response is the variation of a scalar?

Use the source convention δS = ⟨δh, K h⟩ at fixed wave vector. No polynomial
ansatz for S or symmetry of its second derivative is needed. Integration along
straight lines fixes the action up to its value at zero. Comparing the two
orders of addition then proves reciprocity. The last step uses the time-symbol
sign convention of GravitySign to compute momentum and energy.
-/

namespace FromAxioms.VariationalResponse
open Matrix Forces PremiseLinks Reciprocity GravitySign
noncomputable section

abbrev Field := Fin 4 → Fin 4 → ℝ
abbrev Action := (Fin 4 → ℝ) → Field → ℝ
def Sym (h : Field) : Prop := ∀ i j, h i j = h j i

def Generates (S : Action) (a b c d e : ℝ) : Prop :=
  ∀ k (h u : Field), Sym h → Sym u → ∀ t : ℝ,
    HasDerivAt (fun x : ℝ => S k (h + x • u))
      (pair u (candidate a b c d e k (h + t • u))) t

variable {a b c d e : ℝ} {S : Action}

private theorem response (k : Fin 4 → ℝ) (h u v : Field) (t : ℝ) :
    pair v (candidate a b c d e k (h + t • u)) =
      pair v (candidate a b c d e k h) + t * pair v (candidate a b c d e k u) := by
  simp only [pair, candidate_linear, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem affine (f : ℝ → ℝ) (p q : ℝ)
    (H : ∀ t, HasDerivAt f (p + t * q) t) : f 1 - f 0 = p + q / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun x => f x - (x * p + x ^ 2 * q / 2)) 0 t := by
    convert (H t).sub (((hasDerivAt_id' t).mul_const p).add
      ((((hasDerivAt_id' t).pow 2).mul_const q).div_const 2)) using 1 <;> first | rfl | ring
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  linarith

theorem increment (H : Generates S a b c d e) (k : Fin 4 → ℝ) {h u : Field}
    (hh : Sym h) (hu : Sym u) :
    S k (h + u) - S k h =
      pair u (candidate a b c d e k h) + pair u (candidate a b c d e k u) / 2 := by
  have hd := H k h u hh hu
  simp only [response] at hd
  simpa using affine _ _ _ hd

theorem normalized (H : Generates S a b c d e) (k : Fin 4 → ℝ) {u : Field}
    (hu : Sym u) :
    S k u - S k 0 = pair u (candidate a b c d e k u) / 2 := by
  have hz : candidate a b c d e k 0 = 0 := by
    funext i j
    simpa using candidate_linear a b c d e 1 k 0 0 i j
  have hi := increment H k (show Sym 0 from fun _ _ => rfl) hu
  rw [hz, zero_add, show pair u 0 = 0 by simp [pair], zero_add] at hi
  exact hi

theorem reciprocity (H : Generates S a b c d e) : Reciprocal a b c d e := by
  intro k h u hh hu
  have h₁ := increment H k hh hu
  have h₂ := increment H k hu hh
  rw [add_comm u h] at h₂
  linarith [normalized H k hh, normalized H k hu]


def quadratic (a b c d e : ℝ) : Action :=
  fun k h => pair h (candidate a b c d e k h) / 2

theorem generates_quadratic (H : Reciprocal a b c d e) :
    Generates (quadratic a b c d e) a b c d e := by
  intro k h u hh hu t
  let K := candidate a b c d e k
  have expand (x : ℝ) : quadratic a b c d e k (h + x • u) =
      quadratic a b c d e k h + x * pair u (K h) + x ^ 2 * pair u (K u) / 2 := by
    have left (f : Field) : pair (h + x • u) f = pair h f + x * pair u f := by
      simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    unfold quadratic
    rw [left, response, response, ← H k h u hh hu]
    unfold K
    ring
  simp only [expand, response]
  convert (((hasDerivAt_id' t).mul_const (pair u (K h))).const_add
    (quadratic a b c d e k h)).add
    ((((hasDerivAt_id' t).pow 2).mul_const (pair u (K u))).div_const 2) using 1 <;> first | rfl | (unfold K; ring)

theorem action_iff : (∃ S, Generates S a b c d e) ↔ Reciprocal a b c d e :=
  ⟨fun ⟨_, h⟩ => reciprocity h, fun h => ⟨_, generates_quadratic h⟩⟩

theorem conserved_example_has_no_action : ¬ ∃ S, Generates S 1 (-1) 0 0 1 :=
  mt action_iff.mp conserved_not_reciprocal

/-- Velocity Lagrangian relative to rest, in the time-symbol convention. -/
def lagrangian (S : Action) (v : ℝ) :=
  -(S ![1,0,0,0] (shear v) - S ![1,0,0,0] 0)

theorem shear_value (H : Generates S a b c d e) (v : ℝ) :
    lagrangian S v = a * v ^ 2 := by
  have hs : Sym (shear v) := by
    intro i j
    unfold shear
    simp only [and_comm, or_comm]
  rw [lagrangian, normalized H _ hs, ← shear_energy a b c d e]
  simp [pair, kinetic, Fin.sum_univ_four, shear, sgn_1, sgn_2]
  ring

theorem shear_momentum (H : Generates S a b c d e) (v : ℝ) :
    HasDerivAt (lagrangian S) (2 * a * v) v := by
  rw [funext (shear_value H)]
  convert ((hasDerivAt_id' v).pow 2).const_mul a using 1 <;> first | rfl | ring

theorem legendre_energy (H : Generates S a b c d e) (v : ℝ) :
    v * deriv (lagrangian S) v - lagrangian S v = kinetic a b c d e v := by
  rw [(shear_momentum H v).deriv, shear_value H, shear_energy]
  ring

end
end FromAxioms.VariationalResponse
