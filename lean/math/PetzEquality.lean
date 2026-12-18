import math.PetzOptimizer
import math.QuantumChannels

/-!
# From equality of relative entropies to a square-root identity

The nonnegative loss vanishes almost everywhere in the integral
representation. Resolvents separate the finite union of the two sets of
spectral ratios, which permits evaluation at the square root.
-/
namespace Theory.Petz
open Matrix RelativeEntropy StrongSubadditivity QuantumChannels MeasureTheory
open scoped ComplexOrder
noncomputable section

private theorem ae_equal {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t ≤ f t)
    (he : (∫ t in (0 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..1, f t) :
    ∀ᵐ t ∂ ResolventSpan.interval, g t = f t := by
  have ri : ResolventSpan.interval = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (f-g) := by
    rw [← ri]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact sub_nonneg.mpr (hle t ht)
  have z : (∫ t in (0 : ℝ)..1, (f-g) t) = 0 := by
    simp only [Pi.sub_apply,intervalIntegral.integral_sub hf hg,he,sub_self]
  rw [ri]
  filter_upwards [(intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one nn
    (hf.sub hg)).mp z] with t ht
  exact (sub_eq_zero.mp ht).symm

variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype ι] {K : ι → Matrix m n ℂ} {ρ σ : Matrix n n ℂ}

theorem ae_optimizer (hk : ∑ i, (K i)ᴴ * K i = 1)
    (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (hs : Supported ρ σ)
    (he : relativeEntropy (evolve K ρ) (evolve K σ) = relativeEntropy ρ σ)
    (P : Diag ρ) (Q : Diag σ) (R : Diag (evolve K ρ)) (S : Diag (evolve K σ)) :
    ∀ᵐ t ∂ ResolventSpan.interval,
      (pull K (R.eval S (ResolventSpan.kernel t)) - P.eval Q (ResolventSpan.kernel t)) * σ = 0 := by
  have hr := evolve_pos K hp
  have hu := evolve_pos K hq
  have hs' := support_evolve K hs
  obtain ⟨f,hf,ef,mf⟩ := variational hp hq hs
  obtain ⟨g,hg,eg,mg⟩ := variational hr hu hs'
  rw [ef,eg,EReal.coe_eq_coe_iff] at he
  let X t := R.eval S (ResolventSpan.kernel t)
  have lower (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      t * g t ≤ quadraticTest ρ σ t (pull K (X t)) := by
    have h := (mg t ht).unique (optimal hr hu ht (R.solves S hr hu hs' ht))
    rw [h]
    exact pull_test_le hk hp hq ht _
  have upper (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      quadraticTest ρ σ t (pull K (X t)) ≤ t * f t := (mf t ht).2 (Set.mem_range_self _)
  have le (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : g t ≤ f t :=
    le_of_mul_le_mul_left ((lower t ht).trans (upper t ht)) ht.1
  filter_upwards [ae_equal hf hg le he,ae_restrict_mem measurableSet_Ioo] with t ht' ht
  apply unique_on_support hp hq ht (P.solves Q hp hq hs ht)
  rw [← (mf t ht).unique (optimal hp hq ht (P.solves Q hp hq hs ht))]
  exact le_antisymm (upper t ht) (ht' ▸ lower t ht)

open scoped Matrix.Norms.Elementwise in
theorem intertwine (hk : ∑ i, (K i)ᴴ * K i = 1)
    (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (hs : Supported ρ σ)
    (he : relativeEntropy (evolve K ρ) (evolve K σ) = relativeEntropy ρ σ) :
    pull K (root (evolve K ρ) * inverseRoot (evolve K σ)) * root σ = root ρ := by
  let P := diagonalize hp
  let Q := diagonalize hq
  let R := diagonalize (evolve_pos K hp)
  let S := diagonalize (evolve_pos K hq)
  let L : (ℝ → ℝ) →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun f => (pull K (R.eval S f) - P.eval Q f) * σ
      map_add' := by
        intro f g
        simp only [map_add,pull,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib,
          Matrix.sub_mul]
        abel
      map_smul' := by
        intro r f
        simp only [map_smul,pull,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,
          RingHom.id_apply,← smul_sub] }
  let s := P.ratios Q ∪ R.ratios S
  have nn : ∀ x ∈ s, 0 ≤ x := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (P.ratios_nn Q x) (R.ratios_nn S x)
  have dep : ResolventSpan.Depends s L := by
    intro f g e
    have a := P.depends Q f g fun x hx => e x (Finset.mem_union_left _ hx)
    have b := R.depends S f g fun x hx => e x (Finset.mem_union_right _ hx)
    change (pull K (R.eval S f) - P.eval Q f) * σ = (pull K (R.eval S g) - P.eval Q g) * σ
    rw [a,b]
  have z := ResolventSpan.separate s nn L dep (ae_optimizer hk hp hq hs he P Q R S)
    Real.sqrt Real.sqrt_zero
  change (pull K (R.eval S Real.sqrt) - P.eval Q Real.sqrt) * σ = 0 at z
  rw [R.eval_sqrt S (evolve_pos K hp) (evolve_pos K hq),P.eval_sqrt Q hp hq,
    Matrix.sub_mul,sub_eq_zero,Matrix.mul_assoc (root ρ),inv_mul hq] at z
  have e := congrArg (fun T => T * inverseRoot σ) z
  simpa only [Matrix.mul_assoc,mul_inv hq,← show projection σ = root σ * inverseRoot σ from rfl,
    support_root hp hq hs] using e

end
end Theory.Petz
