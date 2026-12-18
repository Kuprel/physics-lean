import math.ChannelExtension
import math.ChannelDistance

/-!
# Entropy rigidity for finite channels

If an output entropy is a function of a coarse output plus an affine
term in the input, no additional information is present in that output.
Even a uniform error of ε bounds the distance between any two outputs
above the same coarse state by 2√ε. This statement is about states on
the given input. It makes no dimension-free diamond norm claim.
-/
namespace Theory.ChannelRigidity
noncomputable section
open Matrix QuantumChannels TraceDistance EntropyRigidity Shannon Real
open scoped ComplexOrder

variable {N M K : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  [Fintype K] [DecidableEq K] {F : Matrix N N ℂ →ₗ[ℂ] Matrix M M ℂ}
  {G : Matrix N N ℂ →ₗ[ℂ] Matrix K K ℂ} {ρ σ : Matrix N N ℂ}

/-- Preserving midpoints is enough. This includes the expected value
of a fixed area operator as well as a state-independent constant. -/
def Affine (a : Matrix N N ℂ → ℝ) : Prop :=
  ∀ ρ σ, 2 * a (half ρ σ) = a ρ + a σ

omit [Fintype N] [DecidableEq N] in
theorem constant (c : ℝ) : Affine (N := N) (fun _ => c) := fun _ _ => two_mul _

omit [DecidableEq N] in
theorem expectation (T : Matrix N N ℂ) : Affine fun ρ => (ρ * T).trace.re := by
  intro ρ σ
  dsimp only
  rw [half,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,Complex.smul_re,
    Complex.add_re,smul_eq_mul]
  ring

omit [Fintype M] [DecidableEq M] in
theorem stable (f : Matrix M M ℂ → ℝ) {a : Matrix N N ℂ → ℝ} (ha : Affine a)
    (hg : IsChannel G) {ε : ℝ}
    (law : ∀ T : Matrix N N ℂ, T.PosSemidef → T.trace = 1 →
      |vonNeumann 1 (G T) - (f (F T) + a T)| ≤ ε)
    (hp : ρ.PosSemidef) (tp : ρ.trace = 1) (hq : σ.PosSemidef) (tq : σ.trace = 1)
    (h : F ρ = F σ) :
    (distance (channel_pos hg hp) (channel_pos hg hq))^2 ≤ 4 * ε := by
  have hF : F (half ρ σ) = F σ := by
    rw [half,F.map_smul_of_tower,map_add,h,← two_smul ℝ,smul_smul]
    norm_num
  have hG : G (half ρ σ) = half (G ρ) (G σ) := by
    rw [half,G.map_smul_of_tower,map_add,half]
  have m := (abs_le.mp (law _ (half_pos hp hq) (half_trace tp tq))).2
  have p := (abs_le.mp (law ρ hp tp)).1
  have q := (abs_le.mp (law σ hq tq)).1
  rw [hF,hG] at m
  rw [h] at p
  linarith only [m,p,q,ha ρ σ,midpoint (channel_pos hg hp) (channel_pos hg hq)
    ((hg.tp _).trans tp) ((hg.tp _).trans tq)]

theorem rigid (f : Matrix M M ℂ → ℝ) {a : Matrix N N ℂ → ℝ} (ha : Affine a)
    (hf : IsChannel F) (hg : IsChannel G)
    (law : ∀ T : Matrix N N ℂ, T.PosSemidef → T.trace = 1 → vonNeumann 1 (G T) = f (F T) + a T)
    (h : F ρ = F σ) : G ρ = G σ := by
  refine extend_agreement hf ?_ h
  intro P Q hp tp hq tq e
  have z := stable (F := F) f ha hg (ε := 0) (fun T ht tt => by
    rw [law T ht tt,sub_self,abs_zero]) hp tp hq tq e
  rw [mul_zero] at z
  exact (distance_zero _ _ ((hg.tp _).trans tp) ((hg.tp _).trans tq)).mp
    (sq_eq_zero_iff.mp (z.antisymm (sq_nonneg _)))

end
end Theory.ChannelRigidity
