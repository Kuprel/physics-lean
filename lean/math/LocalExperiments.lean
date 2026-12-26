import math.RegisterModel

/-!
# Acting on separately prepared bits

Testing a pair device on product inputs suffices. The action on entangled
states follows by linearity, since each Pauli string is a real linear
combination of products of single-bit preparations.
-/
namespace Theory.LocalExperiments
open Matrix Universal ManyBitPauli ManyTables ManyBits TableLocality RegisterPair PairWigner
open StateAutomorphisms PairGates PairGroup KadisonWigner UnitaryActions ModelOperations
open scoped Kronecker ComplexOrder
noncomputable section

variable {m : ℕ} {i j : Fin m}

/-- It suffices to compare the two linear maps on products of pure
states. The Pauli expansion below uses only normalized rank-one factors. -/
theorem pure_product_span {L R : Register m →ₗ[ℝ] Register m}
    (h : ∀ v : Fin m → (Fin 2 → ℂ), (∀ i, star (v i) ⬝ᵥ v i = 1) →
      L (piKron fun i => ketbra (v i) (v i)) = R (piKron fun i => ketbra (v i) (v i)))
    {X : Register m} (hx : X.IsHermitian) : L X = R X := by
  have hs (s : Labels m) : L (pauliString s) = R (pauliString s) := by
    choose v p hv he using fun k => spectral
      (show (pauli4 (s k)).IsHermitian from pauli4_conjTranspose _)
    let a (k : Fin m) (l : Fin 2) := ketbra (v k l) (v k l)
    have eq : pauliString s = ∑ w : Bits m, (∏ k, p k (w k)) •
        piKron (fun k => a k (w k)) := by
      ext x y
      rw [pauliString,piKron_apply]
      simp only [he,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.prod_mul_distrib,Complex.ofReal_prod]
      rfl
    rw [eq]
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun w _ => congrArg ((∏ k, p k (w k)) • ·)
      (h (fun k => v k (w k)) (fun k => by rw [hv,ite_eq_left rfl]))
  have hex : X = ∑ s : Labels m, ((X * pauliString s).trace.re / 2^m) • pauliString s := by
    conv_lhs => rw [expand_hermitian hx]
    simp only [decode,synth,LinearMap.coe_mk,AddHom.coe_mk,← Complex.coe_smul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [hex]
  simp only [map_sum,map_smul,hs]

theorem product_span {L R : Register m →ₗ[ℝ] Register m}
    (h : ∀ a : Fin m → BitMat, (∀ i, a i ∈ densities (Fin 2)) →
      L (piKron a) = R (piKron a)) {X : Register m} (hx : X.IsHermitian) : L X = R X :=
  pure_product_span (fun _ hv => h _ (fun i => ketbra_mem (hv i))) hx

def others (i j : Fin m) (a : Fin m → BitMat) : Spectator i j :=
  Matrix.of fun u v => ∏ k, a k.val (u k) (v k)

theorem split_product (h : i ≠ j) (a : Fin m → BitMat) :
    piKron a = place h (others i j a) (a i ⊗ₖ a j) := by
  ext x y
  let f := fun k => a k (x k) (y k)
  change ∏ k, f k = f i * f j * ∏ k : {k : Fin m // k ≠ i ∧ k ≠ j}, f k.val
  have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i), ← Finset.mul_prod_erase _ f hm,
    ← mul_assoc, Finset.prod_subtype _ (p := fun k => k ≠ i ∧ k ≠ j)
      (fun k => by simp [and_comm]) f]
end
end Theory.LocalExperiments
