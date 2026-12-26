import math.WeylConstruction

/-!
# Gaussian reconstruction from positive two-point readings

Tests may form an infinite set. Only the finite support of a linear
combination enters a positivity check. The scalar exponential is taken
entry by entry. Null combinations disappear in the Hilbert completion.
-/

namespace Theory.GaussianReadings
noncomputable section
open Filter Topology Matrix GramCompletion CyclicIsometry
open scoped ComplexOrder ComplexConjugate InnerProductSpace
universe u
variable {F : Type u}

theorem rank_one (a : F → ℂ) :
    (Matrix.of fun f g => conj (a f) * a g).PosSemidef := by
  refine ⟨IsHermitian.ext (fun i j => ?_),fun x => ?_⟩
  · simp [mul_comm]
  · have h := star_mul_self_nonneg (x.sum fun f c => a f * c)
    simp only [of_apply,starRingEnd_apply,Finsupp.sum,star_sum,star_mul,
      Finset.sum_mul,Finset.mul_sum,mul_assoc] at h ⊢
    rw [Finset.sum_comm] at h
    exact h

theorem pointwise_limit {K : Matrix F F ℂ} (A : ℕ → Matrix F F ℂ)
    (pos : ∀ n, (A n).PosSemidef)
    (lim : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (K i j))) :
    K.PosSemidef := by
  refine ⟨IsHermitian.ext (fun i j => ?_),fun x => ?_⟩
  · have e : Tendsto (fun n => A n i j) atTop (𝓝 (star (K j i))) :=
      (lim j i).star.congr fun n => (pos n).1.apply i j
    exact tendsto_nhds_unique e (lim i j)
  · let : OrderClosedTopology ℂ := Complex.orderClosedTopology
    have e : Tendsto
        (fun n => x.sum fun i a => x.sum fun j b => star a * A n i j * b)
        atTop (𝓝 (x.sum fun i a => x.sum fun j b => star a * K i j * b)) := by
      unfold Finsupp.sum
      exact tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun j _ => ((lim i j).const_mul _).mul_const _
    exact ge_of_tendsto' e (fun n => (pos n).2 x)

theorem powers {K : Matrix F F ℂ} (h : K.PosSemidef) (m : ℕ) :
    (Matrix.of fun i j => K i j ^ m).PosSemidef := by
  induction m with
  | zero => simpa using rank_one (fun _ : F => 1)
  | succ m ih =>
    exact ih.hadamard h

theorem exponential {K : Matrix F F ℂ} (h : K.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (K i j)).PosSemidef := by
  apply pointwise_limit (fun n => Matrix.of fun i j => (1 + K i j / (n:ℂ)) ^ n)
  · intro n
    apply powers (K := Matrix.of fun i j => 1 + K i j / (n:ℂ))
    convert! (rank_one (fun _ : F => 1)).add
      (h.smul (show 0 ≤ (n:ℝ)⁻¹ by positivity)) using 1
    ext i j
    simp [Complex.real_smul,div_eq_inv_mul]
  · exact fun i j => Complex.tendsto_one_add_div_pow_exp (K i j)

variable [AddCommGroup F] (C : F →+ F →+ ℂ)
  (pos : (Matrix.of fun i j => C i j).PosSemidef)

include pos in
theorem symmetry (f g : F) : C g f = conj (C f g) :=
  (pos.1.apply g f).symm

include pos in
theorem positive_kernel :
    (Matrix.of (WeylConstruction.kernel C)).PosSemidef := by
  convert! (rank_one (fun f => Complex.exp (-(C f f)/2))).hadamard
    (exponential pos) using 1
  ext i j
  simp only [of_apply,hadamard_apply,WeylConstruction.kernel,← Complex.exp_conj,
    map_div₀,map_neg,map_ofNat,← symmetry C pos,← Complex.exp_add]
  congr 1
  ring

section Completion
variable {K : Matrix F F ℂ} (h : K.PosSemidef)

@[instance_reducible] def core : PreInnerProductSpace.Core ℂ (F →₀ ℂ) where
  inner x y := x.sum fun i a => y.sum fun j b => star a * K i j * b
  conj_inner_symm x y := by
    rw [Finsupp.sum_comm]
    simp only [starRingEnd_apply,Finsupp.sum,star_sum,star_mul,star_star,h.1.apply,mul_assoc]
  re_inner_nonneg x := (Complex.nonneg_iff.mp (h.2 x)).1
  add_left _ _ _ := by
    rw [Finsupp.sum_add_index'] <;> simp [Finsupp.sum,add_mul,Finset.sum_add_distrib]
  smul_left _ _ _ := by
    rw [Finsupp.sum_smul_index] <;>
      simp [Finsupp.sum,Finset.mul_sum,star_mul,mul_left_comm,mul_comm]

def realization := build (core h)

def packet (f : F) := (realization h).j (Finsupp.single f 1)

omit [AddCommGroup F] in
theorem gram (f g : F) : ⟪packet h f,packet h g⟫_ℂ = K f g := by
  rw [packet,packet,(realization h).gram]
  change (Finsupp.single f (1:ℂ)).sum (fun i a =>
    (Finsupp.single g (1:ℂ)).sum fun j b => star a * K i j * b) = K f g
  rw [Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp)]
  simp

omit [AddCommGroup F] in
theorem cyclic : Total (packet h) := by
  intro y hy
  apply GramCompletion.total (realization h) y
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp [inner_add_left, hx,hz]
  | single f r =>
    have e : Finsupp.single f r = r • (Finsupp.single f (1:ℂ)) := by simp
    rw [e,map_smul,inner_smul_left]
    exact mul_eq_zero_of_right _ (hy f)

end Completion

/-- Construction of the actual representation, including the cyclic vector. -/
structure State (C : F →+ F →+ ℂ) where
  E : Type u
  [norm : NormedAddCommGroup E]
  [space : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  Ω : E
  W : F → E →L[ℂ] E
  unit : W 0 = 1
  adj : ∀ f, star (W f) = W (-f)
  law : ∀ f g, W f * W g = Complex.exp (-Complex.I * (C f g).im) • W (f+g)
  gaussian : ∀ f, ⟪Ω,W f Ω⟫_ℂ = Complex.exp (-(C f f)/2)
  total : Total (fun f => W f Ω)

attribute [instance] State.norm State.space State.complete

include pos in
theorem reconstruct : Nonempty (State C) := by
  let h := positive_kernel C pos
  obtain ⟨W,w,a,e,g,t⟩ := WeylConstruction.vacuum C (symmetry C pos)
    (packet h) (cyclic h) (gram h)
  exact ⟨{ E := (realization h).F, Ω := packet h 0, W := W,
           unit := w, adj := a, law := e, gaussian := g, total := t }⟩

end
end Theory.GaussianReadings
