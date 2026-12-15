import FromAxioms.RegisterModel

/-!
# Acting on separately prepared bits

Testing a pair device on product inputs suffices. The action on entangled
states follows by linearity, since each Pauli string is a real linear
combination of products of single-bit preparations.
-/
namespace FromAxioms.LocalExperiments
open Matrix Universal ManyBitPauli ManyTables ManyBits TableLocality RegisterPair PairWigner
open StateAutomorphisms PairGates PairGroup KadisonWigner UnitaryActions ModelOperations
open scoped Kronecker ComplexOrder
noncomputable section

variable {m : ℕ} {i j : Fin m}

theorem product_span {L R : Register m →ₗ[ℝ] Register m}
    (h : ∀ a : Fin m → BitMat, (∀ i, a i ∈ densities (Fin 2)) →
      L (piKron a) = R (piKron a)) {X : Register m} (hx : X.IsHermitian) : L X = R X := by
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
      (h _ (fun k => ketbra_mem (by rw [hv,if_pos rfl])))
  have hex : X = ∑ s : Labels m, ((X * pauliString s).trace.re / 2^m) • pauliString s := by
    conv_lhs => rw [expand_hermitian hx]
    simp only [decode,synth,LinearMap.coe_mk,AddHom.coe_mk,← Complex.coe_smul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [hex]
  simp only [map_sum,map_smul,hs]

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

variable {F : ℕ → StateCount.System} {n : ℕ} {T : Tables F} {b : Sites F}
  {D : PairFromModel.Changes} {J : Chart} {O : Operations (F (size n)).Space}

/-- On uncorrelated inputs, plug the same two-port device into the
first site and one other. Every unused bit keeps its own input. -/
def LocalUse (T : Tables F) (b : Sites F) (n : ℕ) (D : PairFromModel.Changes)
    (J : Chart) (O : Operations (F (size n)).Space) : Prop :=
  ∀ j : Fin (n+1), ∀ h : 0 ≠ j, ∀ R ∈ D, ∃ g ∈ O.changes,
    ∀ a : Fin (n+1) → BitMat, (∀ k, a k ∈ densities (Fin 2)) →
    ∀ B ∈ densities Index, R (point J (a 0 ⊗ₖ a j)) = point J B →
    ∀ x, matrix T b n x = piKron a → matrix T b n (g x) = place h (others 0 j a) B

theorem first_gates (hl : LocalUse T b n D J O)
    (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (j : Fin (n+1)) (h : 0 ≠ j) (U : Mat) (hu : Uᴴ * U = 1) :
    Implements (⇑(matrix T b n) '' O.states) (changes O (matrix T b n)) (onPair h U) := by
  let C := matrix T b n
  obtain ⟨_,R,hr,he⟩ := hd U hu
  obtain ⟨g,hg,hg'⟩ := hl j h R hr
  let L := C ∘ₗ g ∘ₗ C.leftInverse
  have hL (x) : L (C x) = C (g x) := by
    change C (g (C.leftInverse (C x))) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (matrix_injective T b n))]
  refine ⟨L,⟨g,hg,fun x _ => hL x⟩,?_⟩
  rintro _ ⟨x,_,rfl⟩
  apply product_span _ (matrix_hermitian T b x)
  intro a ha
  have hm := product_mem (ha 0) (ha j)
  have hh : (piKron a).IsHermitian := by
    rw [IsHermitian,piKron_star]
    exact congrArg piKron (funext fun k => (ha k).1.isHermitian.eq)
  obtain ⟨z,hz⟩ := matrix_onto T b hh
  have eq : L (piKron a) = C (g z) := by rw [← hz]; exact hL z
  rw [eq,split_product h,place_conj]
  exact hg' a ha _ (conj_mem hu hm) (he _ hm) z hz

end
end FromAxioms.LocalExperiments
