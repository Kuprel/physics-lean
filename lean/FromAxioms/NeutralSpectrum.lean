import FromAxioms.ChiralAlgebra
import FromAxioms.RegulatedWard

/-!
# Measuring the neutral part of the anomaly tensor

Each Hermitian neutral generator is tested in its own spectral basis.
In particular the different generators need not commute. The measured
amplitudes, including those of sums of at most three generators, replace
the two vanishing-trace hypotheses in the algebraic extension theorem.
-/
namespace FromAxioms.NeutralSpectrum
open Matrix ChiralAlgebra RegulatedWard ChiralRegulator HigherSpin
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (Γ : Mat K) {X : Mat K}

def weight (hX : X.IsHermitian) (i : K) :=
  let U : Mat K := hX.eigenvectorUnitary
  (star U * Γ * U) i i

theorem moment (hX : X.IsHermitian) (n : ℕ) :
    (Γ * X^n).trace = ∑ i, weight Γ hX i * (hX.eigenvalues i : ℂ)^n := by
  have h := congrArg (fun M : Mat K => (Γ * M^n).trace) hX.spectral_theorem
  refine h.trans ?_
  rw [← map_pow,diagonal_pow,Unitary.conjStarAlgAut_apply,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc]
  simp only [trace,diag_apply,mul_diagonal,Pi.pow_apply,Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal,weight]

variable (D : Geometry K) {τ g : ℝ} (B C : Background)

def test (τ g : ℝ) (hX : X.IsHermitian) :=
  Stable D (fun n ε => soft 1
    (fun i => weight Γ hX i * (insertion B τ g (hX.eigenvalues i) n : ℂ)) D.p D.q ε)

theorem test_iff (ht : 0 < τ) (hX : X.IsHermitian) :
    test Γ D B τ g hX ↔ (Γ * X^3).trace +
      ((g^2 * ChiralRegulator.index B : ℝ) : ℂ) * (Γ * X).trace = 0 := by
  let w := fun n i => weight Γ hX i * (insertion B τ g (hX.eigenvalues i) n : ℂ)
  let v := fun i => weight Γ hX i * (((hX.eigenvalues i)^3 +
    g^2 * ChiralRegulator.index B * hX.eigenvalues i : ℝ) : ℂ)
  have hm := conservation D w v (fun i =>
    ((insertion_limit ht B g (hX.eigenvalues i)).ofReal).const_mul _)
    (fun _ _ => 0) (fun _ => by simp)
  simp only [add_zero] at hm
  refine hm.trans ?_
  have h₁ := moment Γ hX 1
  simp only [pow_one] at h₁
  suffices he : ∑ i, v i = (Γ * X^3).trace +
      ((g^2 * ChiralRegulator.index B : ℝ) : ℂ) * (Γ * X).trace by rw [he]
  rw [moment Γ hX,h₁,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [v]
  push_cast
  ring

def both (τ g : ℝ) (hX : X.IsHermitian) := test Γ D B τ g hX ∧ test Γ D C τ g hX

variable (ht : 0 < τ) (hg : g ≠ 0) (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)

include ht hg hi in
theorem extract (hX : X.IsHermitian) (h : both Γ D B C τ g hX) :
    (Γ * X).trace = 0 ∧ (Γ * X^3).trace = 0 := by
  rw [both,test_iff Γ D B ht,test_iff Γ D C ht] at h
  have hn : (((g^2 * ChiralRegulator.index B : ℝ) : ℂ) -
      ((g^2 * ChiralRegulator.index C : ℝ) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sub,← mul_sub]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hg) (sub_ne_zero.mpr hi))
  have he := (mul_eq_zero.mp (show (((g^2 * ChiralRegulator.index B : ℝ) : ℂ) -
      ((g^2 * ChiralRegulator.index C : ℝ) : ℂ)) * (Γ*X).trace = 0 from by
        linear_combination h.1 - h.2)).resolve_left hn
  exact ⟨he,by simpa [he] using h.1⟩

private theorem polarize (A B C : Mat K) (ha : A*Γ = Γ*A)
    (hb : B*Γ = Γ*B) (hc : C*Γ = Γ*C) :
    (Γ * (A+B+C)^3).trace - (Γ * (A+B)^3).trace - (Γ * (B+C)^3).trace -
      (Γ * (C+A)^3).trace + (Γ * A^3).trace + (Γ * B^3).trace + (Γ * C^3).trace =
        3 * cubic Γ A B C := by
  have hs : (A+B+C)^3 - (A+B)^3 - (B+C)^3 - (C+A)^3 + A^3 + B^3 + C^3 =
      (A*B*C + A*C*B) + (B*C*A + B*A*C) + (C*A*B + C*B*A) := by noncomm_ring
  have ht := congrArg (fun M => (Γ * M).trace) hs
  simp only [Matrix.mul_sub,Matrix.mul_add,trace_sub,trace_add] at ht
  have sum (X Y Z : Mat K) : (Γ * (X*Y*Z)).trace + (Γ * (X*Z*Y)).trace =
      cubic Γ X Y Z := by rw [cubic,Matrix.mul_add,trace_add]
  rw [ht,sum,sum,sum]
  rw [cycle Γ C A B ha hb,cycle Γ B C A hc ha]
  ring

variable {N : Type*} [Fintype N] (T : N → Mat K) (e : N → ℝ)
    (grade : ∀ i, T i * Γ = Γ * T i)
    (herm : ∀ i, e i = 0 → (T i).IsHermitian)

/-- Only singleton, pair and triple sums of neutral generators enter. -/
def probes (τ g : ℝ) (herm : ∀ i, e i = 0 → (T i).IsHermitian) :=
  ∀ i j k (hi : e i = 0) (hj : e j = 0) (hk : e k = 0),
    both Γ D B C τ g (herm i hi) ∧
    both Γ D B C τ g ((herm i hi).add (herm j hj)) ∧
    both Γ D B C τ g (((herm i hi).add (herm j hj)).add (herm k hk))

omit [Fintype N] in
include ht hg hi grade in
theorem neutral (tested : probes Γ D B C T e τ g herm) :
    (∀ a, e a = 0 → (Γ*T a).trace = 0) ∧
    (∀ i j k, e i = 0 → e j = 0 → e k = 0 → cubic Γ (T i) (T j) (T k) = 0) := by
  constructor
  · intro a ha
    exact (extract Γ D B C ht hg hi _ (tested a a a ha ha ha).1).1
  intro i j k ha hb hc
  have a := tested i j k ha hb hc
  have b := tested j k i hb hc ha
  have c := tested k i j hc ha hb
  have h := polarize Γ _ _ _ (grade i) (grade j) (grade k)
  rw [(extract Γ D B C ht hg hi _ a.2.2).2,
    (extract Γ D B C ht hg hi _ a.2.1).2,(extract Γ D B C ht hg hi _ b.2.1).2,
    (extract Γ D B C ht hg hi _ c.2.1).2,(extract Γ D B C ht hg hi _ a.1).2,
    (extract Γ D B C ht hg hi _ b.1).2,(extract Γ D B C ht hg hi _ c.1).2] at h
  simpa using h.symm

include ht hg hi grade in
theorem full (tested : probes Γ D B C T e τ g herm)
    (f : N → N → N → ℂ) (h : N) (hh : e h = 0)
    (closed : ∀ i j, bracket (T i) (T j) = ∑ k, f i j k • T k)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (metric : LinearMap.BilinForm ℝ V) (p : Fin 3 → V) (q : V)
    (hq : ∀ n, metric (p n) q ≠ 0) (lam : K → ℝ)
    (hT : T h = Matrix.diagonal fun i => (lam i : ℂ))
    (frames : ∀ (a : N) (i j : K) (ε : V) (c : ℝ),
      T a i j * (Forces.soft1 metric ![-1, -1, 1] ![lam j, e a, lam i] p q (ε + c • q) : ℂ)
        = T a i j * (Forces.soft1 metric ![-1, -1, 1] ![lam j, e a, lam i] p q ε : ℂ)) :
    (∀ a, (Γ*T a).trace = 0) ∧ (∀ a b c, cubic Γ (T a) (T b) (T c) = 0) := by
  obtain ⟨linear,diag⟩ := neutral Γ D B C ht hg hi T e grade herm tested
  exact from_absorption Γ T f h e closed grade hh diag metric p q hq lam hT frames linear

end
end FromAxioms.NeutralSpectrum
