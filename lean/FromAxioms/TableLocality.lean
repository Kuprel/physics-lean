import FromAxioms.ManyTables

/-!
# From changes of product tables to gates on the whole register

Locality only specifies how the change acts on a pair with independent
spectators. First extend from normalized pair states to the Hermitian
span by spectral expansion. Then apply the formula to the Pauli strings.
-/
namespace FromAxioms.TableLocality
open Matrix Universal ManyBitPauli ManyTables RegisterPair StateAutomorphisms
open PairWigner PairGates KadisonWigner
open scoped Kronecker ComplexOrder
noncomputable section
variable {m : ℕ} {i j : Fin m}

abbrev Spectator (i j : Fin m) := Matrix (Rest i j) (Rest i j) ℂ

def place (h : i ≠ j) (Y : Spectator i j) : Mat →ₗ[ℝ] Register m where
  toFun A := (A ⊗ₖ Y).submatrix (separate h) (separate h)
  map_add' := by intros; rw [add_kronecker]; rfl
  map_smul' := by intros; rw [smul_kronecker]; rfl

theorem place_hermitian (h : i ≠ j) {Y : Spectator i j} {A : Mat}
    (hy : Y.IsHermitian) (ha : A.IsHermitian) : (place h Y A).IsHermitian := by
  apply Matrix.IsHermitian.submatrix
  rw [IsHermitian,conjTranspose_kronecker,ha.eq,hy.eq]

theorem place_conj (h : i ≠ j) (Y : Spectator i j) (U A : Mat) :
    conjN (onPair h U) (place h Y A) = place h Y (conjN U A) := by
  change onPair h U * (A ⊗ₖ Y).submatrix (separate h) (separate h) * (onPair h U)ᴴ = _
  rw [onPair,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
    conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_one,
    one_mul, mul_one]
  rfl

theorem string_split (h : i ≠ j) (s : Labels m) :
    ∃ A : Mat, ∃ Y : Spectator i j, A.IsHermitian ∧ Y.IsHermitian ∧ pauliString s = place h Y A := by
  let Y : Spectator i j := Matrix.of fun u v => ∏ k, pauli4 (s k.val) (u k) (v k)
  refine ⟨pauli4 (s i) ⊗ₖ pauli4 (s j),Y,?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_kronecker,pauli4_conjTranspose,pauli4_conjTranspose]
  · ext x y
    simp only [Y,conjTranspose_apply,of_apply,star_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact congrArg (fun X => X (x k) (y k)) (pauli4_conjTranspose (s k.val))
  · ext x y
    let f := fun k => pauli4 (s k) (x k) (y k)
    change ∏ k, f k = f i * f j * ∏ k : {k : Fin m // k ≠ i ∧ k ≠ j}, f k.val
    have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i), ← Finset.mul_prod_erase _ f hm,
      ← mul_assoc, Finset.prod_subtype _ (p := fun k => k ≠ i ∧ k ≠ j)
        (fun k => by simp [and_comm]) f]

theorem product_ext (h : i ≠ j) {L R : Register m →ₗ[ℝ] Register m}
    (he : ∀ A ∈ densities Index, ∀ Y : Spectator i j, Y.IsHermitian →
      L (place h Y A) = R (place h Y A)) {X : Register m} (hx : X.IsHermitian) : L X = R X := by
  have hs (s : Labels m) : L (pauliString s) = R (pauliString s) := by
    obtain ⟨A,Y,ha,hy,hs⟩ := string_split h s
    obtain ⟨v,p,hv,ha'⟩ := spectral ha
    rw [hs,ha']
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg (p k • ·) (he _ (ketbra_mem
      (show star (v k) ⬝ᵥ v k = 1 by rw [hv, if_pos rfl])) Y hy)
  have hex : X = ∑ s : Labels m, ((X * pauliString s).trace.re / 2^m) • pauliString s := by
    conv_lhs => rw [expand_hermitian hx]
    simp only [decode,synth,LinearMap.coe_mk,AddHom.coe_mk,← Complex.coe_smul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [hex]
  simp only [map_sum,map_smul,hs]

variable {F : ℕ → StateCount.System} {n : ℕ}
  {T : Tables F} {b : Sites F}
  {D : PairFromModel.Changes} {J : Chart}

/-- The chosen site charts work simultaneously for every pair. The
action on a separate pair agrees with its own chart, with the remaining
tensor factor unchanged. We state it on the spectator span. -/
def CompatibleCharts (T : Tables F) (b : Sites F) (n : ℕ)
    (D : PairFromModel.Changes) (J : Chart)
    (G : Set (Module.End ℝ (F (size n)).Space)) : Prop :=
  ∀ i j : Fin (n+1), ∀ h : i ≠ j, ∀ R ∈ D, ∃ g ∈ G,
    ∀ A ∈ densities Index, ∀ B ∈ densities Index, R (point J A) = point J B →
    ∀ Y : Spectator i j, Y.IsHermitian → ∀ x, matrix T b n x = place h Y A →
      matrix T b n (g x) = place h Y B

theorem gate_on_tables {G : Set (Module.End ℝ (F (size n)).Space)}
    (hl : CompatibleCharts T b n D J G) (hd : PairGroup.Exact D J)
    {i j : Fin (n+1)} (h : i ≠ j) {U : Mat} (hu : Uᴴ * U = 1) :
    ∃ g ∈ G, ∀ x, matrix T b n (g x) = conjN (onPair h U) (matrix T b n x) := by
  obtain ⟨_,R,hr,he⟩ := hd.1 U hu
  obtain ⟨g,hg,hg'⟩ := hl i j h R hr
  let C := matrix T b n
  let L := C ∘ₗ g ∘ₗ C.leftInverse
  have hL (x) : L (C x) = C (g x) := by
    change C (g (C.leftInverse (C x))) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (matrix_injective T b n))]
  refine ⟨g,hg,fun x => ?_⟩
  rw [← hL]
  refine product_ext h (fun A ha Y hy => ?_) (matrix_hermitian T b x)
  obtain ⟨y,hy'⟩ := matrix_onto T b (place_hermitian h hy ha.1.isHermitian)
  rw [place_conj,← hy',hL]
  exact hg' A ha _ (UnitaryActions.conj_mem hu ha) (he A ha) Y hy y hy'

end
end FromAxioms.TableLocality
