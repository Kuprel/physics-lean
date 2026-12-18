import math.SoftProcess

/-!
# External-leg factorization for a finite scattering experiment

Construct the numerators in the normalization of TreePoles. The pole
coefficient is computed separately for each external state before summing.
A regular internal response and a finite subleading limit are conclusions.
-/
namespace Theory.SoftShell
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {u : ∀ i, X i} {j : ℕ} {e : V}
namespace Process
variable (B : Process u j e)

theorem wave (i : ι) :
    (B.leg i).numerator 0 =
      (B.w i * mink (B.P i) e ^ (j+1) / mink (B.P i) B.Q) • u i := by
  have hn : minkowski (B.s i • B.q) (B.s i • B.q) = 0 := by
    simp [map_smul, B.null]
  have ha : minkowski (B.p i) (B.s i • B.q) ≠ 0 := by
    rcases B.sign i with h | h <;> simp [h, B.away]
  rw [(B.leg i).residue hn ha, P, Q, dot, map_smul, smul_eq_mul, w, S]
  congr 1
  rcases B.sign i with h | h <;> rw [h, pow_succ] <;> push_cast <;> ring

variable [DecidableEq ι]

def N (i : ι) (t : ℝ) :=
  2 * B.S i * mink (B.P i) B.Q * B.hard.insert i t ((B.leg i).numerator t)

/-- Neither the off-shell continuation of the states nor the choice of
complement used to solve the equation enters the individual residues. -/
theorem residues :
    Residues (j+1) B.w B.P e B.S B.N (B.hard.H u) := by
  intro i
  rw [N, B.wave, B.hard.parallel]
  have h := B.kin.away i
  field_simp

variable [∀ i, CompleteSpace (X i)]

theorem smooth (i : ι) : DifferentiableAt ℝ (B.N i) 0 :=
  (B.hard.insert_diff i (B.leg i).differentiable).const_mul _

/-- The sum over external legs is independent of solvability. -/
theorem tree_value {t : ℝ} (hp : 0 < t) :
    B.hard.K t (1, fun i => t⁻¹ • (B.leg i).numerator t) =
      tree B.P B.Q B.S B.m B.N B.hard.internal t := by
  rw [B.hard.split, tree]
  apply congrArg (fun z => B.hard.internal t + z)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.hard.insert_smul, Complex.real_smul, Complex.ofReal_inv, N, pole B.kin]
  have hq := B.kin.away i
  have hn := Complex.ofReal_ne_zero.mpr (show 0 < t from hp).ne'
  rcases B.kin.sign i with h | h <;> rw [h] <;> field_simp

theorem attachments (projected : B.Projected) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, B.Signal t a ↔
      a = tree B.P B.Q B.S B.m B.N B.hard.internal t := by
  filter_upwards [B.solve projected, self_mem_nhdsWithin] with t ht hp a
  rw [ht,B.tree_value hp]

variable {B} {A : ℝ → ℂ}

/-- An observation need only agree locally with the field equations. -/
def Observed (B : Process u j e) (A : ℝ → ℂ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), B.Signal t (A t)

theorem Observed.factorizes (h : B.Observed A) :
    A =ᶠ[𝓝[>] 0] tree B.P B.Q B.S B.m B.N B.hard.internal := by
  filter_upwards [h,B.signal_value,self_mem_nhdsWithin] with t ht ha hp
  exact (ha _ ht).trans (B.tree_value hp)

theorem Observed.expansion (h : B.Observed A) :
    Expansion A (soft (j+1) B.w B.P B.Q e * B.hard.H u) := by
  obtain ⟨hl, d, hd⟩ := leading B.kin B.smooth B.hard.regular B.residues
  exact ⟨hl.congr' (h.factorizes.mono fun _ he => by rw [← he]),
    d, hd.congr' (h.factorizes.mono fun _ he => by rw [← he])⟩

theorem Observed.bounded (h : B.Observed A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖A t - soft (j+1) B.w B.P B.Q e * B.hard.H u / t‖ ≤ C :=
  h.expansion.bounded

end Process
end
end Theory.SoftShell

namespace Theory.SoftShell
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {u : ∀ i, X i} {j : ℕ} {e : V}

/-- The full scattering premise used in the soft-theorem argument.
Lorentz covariance and the nonvanishing hard process are independent
of external-leg factorization. -/
theorem scattering [∀ i, CompleteSpace (X i)] {w : ι → ℂ} {p : ι → V}
    {H : ℂ} {A : ℝ → ℝ → ℝ → ℂ} (hh : H ≠ 0)
    (hl : ∀ a b, ∀ᶠ t in 𝓝[>] (0 : ℝ), A a b t = A 0 0 t)
    (frames : ∀ a b, ∃ (u : ∀ i, X i) (B : Process u j pol),
      B.P = frame p a b ∧ B.Q = HigherSpin.qUp ∧ B.w = w ∧ B.hard.H u = H ∧ B.Observed (A a b)) :
    Scattering (j+1) w p H A := by
  classical
  refine ⟨hh, hl, ?_⟩
  intro a b
  obtain ⟨u, B, hp, hq, hw, hH, h⟩ := frames a b
  rw [← hp, ← hq, ← hw, ← hH]
  exact ⟨_, _, _, _, B.kin, B.smooth, B.hard.regular, B.residues, h.factorizes⟩

end
end Theory.SoftShell
