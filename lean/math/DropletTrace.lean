import math.DropletVector

/-!
# Creation and annihilation as complex moments

For each degree, including degrees exceeding the rank, compressing
the ordinary moment to the relative space implements the centered
power sum. The opposite orientation gives its polynomial adjoint.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory MatrixOscillator Real CompletedFock
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

def orient (b : Bool) (z : ℂ) := if b then z else conj z

def mode (n k : ℕ) (b : Bool) (y : ℝ) :=
  let A := instrument (particleOccupation n) k y
  if b then A else A.adjoint

theorem switch (n k : ℕ) (b : Bool) (y : ℝ) :
    (mode n k b y).adjoint = mode n k (!b) y := by
  cases b <;> simp [mode]

theorem oriented_pair (p q : relative n) (f : ℂ → ℂ) (b : Bool) :
    (∫ z, orient b (f z) * particleSymbol p q z) =
      if b then ∫ z, f z * particleSymbol p q z
      else conj (∫ z, f z * particleSymbol q p z) := by
  cases b
  · simp only [orient,Bool.false_eq_true,ite_false,← integral_conj,map_mul,particleSymbol,Husimi.reverse]
  · rfl

theorem mode_pair (p q : relative n) (k : ℕ) (b : Bool) {y : ℝ} (hy : 0 < y) :
    (π:ℂ) * ⟪particleVector n p,mode n k b y (particleVector n q)⟫_ℂ =
      ∫ z, orient b (window k y z) * particleSymbol p q z := by
  have t (x v : relative n) := instrument_pair (continuous_particle n)
    (fun z => (particle_valid n z).contraction) k hy (particleVector n x) (particleVector n v)
  simp only [particle_read] at t
  rw [oriented_pair p q (window k y)]
  cases b
  · simp only [mode,Bool.false_eq_true,ite_false,ContinuousLinearMap.adjoint_inner_right]
    rw [← inner_conj_symm,← t,map_mul,Complex.conj_ofReal]
  · exact t _ _

variable [NeZero n]

def insert (k : ℕ) (q : relative n) : relative n :=
  ⟨particlePower n k * q.val,by
    rw [← restrict_power]
    exact relative_mul (power_mem _) q.property⟩

def erase (k : ℕ) (q : relative n) : relative n :=
  ⟨lower id k (particlePower n k) q.val,by
    rw [lower,LinearMap.smul_apply,real_power,← restrict_power]
    exact (relative n).smul_mem _ (relative_iter (power_mem _) q.property _)⟩

def move (k : ℕ) (b : Bool) (q : relative n) := if b then insert k q else erase k q

theorem insert_orbital (k : ℕ) (q : relative n) :
    orbital (insert k q) = particlePower n k * orbital q := (mul_smul_comm _ _ _).symm

theorem erase_orbital (k : ℕ) (q : relative n) :
    orbital (erase k q) = lower id k (particlePower n k) (orbital q) :=
  (map_smul _ _ _).symm

theorem insert_adjoint (k : ℕ) (p q : relative n) :
    ⟪particleVector n (insert k p),particleVector n q⟫_ℂ =
      ⟪particleVector n p,particleVector n (erase k q)⟫_ℂ := by
  have t := lower_adjoint (show Function.Involutive (id : Fin n → Fin n) from fun _ => rfl) (particle_homogeneous n k) (orbital p) (orbital q)
  rw [← insert_orbital,← erase_orbital,orbital_embed,orbital_embed,orbital_embed,orbital_embed] at t
  exact t

theorem move_pair (p q : relative n) (k : ℕ) (b : Bool) :
    (π:ℂ) * ⟪particleVector n p,particleVector n (move k b q)⟫_ℂ =
      ∫ z : ℂ, orient b (z^k) * particleSymbol p q z := by
  have t (x v : relative n) := centered_moment x v k
  simp only [← insert_orbital,orbital_embed] at t
  rw [oriented_pair p q (fun z => z^k)]
  cases b
  · simp only [move,Bool.false_eq_true,ite_false,particleSymbol,t,map_mul,Complex.conj_ofReal,
      inner_conj_symm,← insert_adjoint]
    rfl
  · exact (t _ _).symm

end
end Theory.Droplet.Multipole
