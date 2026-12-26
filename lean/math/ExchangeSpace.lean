import math.DiagonalEnergy

/-!
# Fock spaces in ordered coordinates

A word is an ordered list of one-particle basis indices. Its length is the
particle number, including zero. The full orthogonal sum is ℓ² on these
words. The symmetric and alternating subspaces are defined by adjacent
exchanges anywhere in a word. We build their Hilbert bases from finite
orbits, with one amplitude per distinct ordering.
-/
namespace Theory.ExchangeSpace

open DiagonalEnergy Complex
open scoped InnerProductSpace
noncomputable section

variable {M J : Type*}

abbrev Full (M : Type*) := Space (List M)

def Exchange (ε : ℂ) (f : List M → ℂ) :=
  ∀ (p : List M) (a b : M) (q : List M), f (p ++ a :: b :: q) = ε * f (p ++ b :: a :: q)

def sector (M : Type*) (ε : ℂ) : Submodule ℂ (Full M) where
  carrier := {x | Exchange ε x}
  zero_mem' := by intro p a b q; simp
  add_mem' {x y} hx hy := by
    intro p a b q
    simp only [FunLike.coe_add, Pi.add_apply, hx p a b q, hy p a b q, mul_add]
  smul_mem' c x hx := by
    intro p a b q
    change c * x (p ++ a :: b :: q) = _ * (c * _)
    rw [hx p a b q, mul_left_comm]

theorem eval_cont (w : List M) : Continuous fun x : Full M => x w := by
  classical
  have e : (fun x : Full M => x w) = (fun x : Full M => ⟪ket w 1, x⟫_ℂ) := by
    funext x
    simp [ket, lp.inner_single_left, RCLike.inner_apply]
  rw [e]
  exact continuous_const.inner continuous_id

theorem closed (M : Type*) (ε : ℂ) : IsClosed (sector M ε : Set (Full M)) := by
  have e : (sector M ε : Set (Full M)) =
      ⋂ p : List M, ⋂ a : M, ⋂ b : M, ⋂ q : List M,
        {x | x (p ++ a :: b :: q) = ε * x (p ++ b :: a :: q)} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iInter fun p => isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_iInter fun q =>
    isClosed_eq (eval_cont _) (continuous_const.mul (eval_cont _))

instance (M : Type*) (ε : ℂ) : CompleteSpace (sector M ε) := (closed M ε).completeSpace_coe

/-- A value unchanged by an adjacent swap is unchanged by a permutation. -/
theorem perm {f : List M → ℂ} (h : Exchange 1 f) {w v : List M} (e : w.Perm v) :
    f w = f v := by
  suffices ∀ p : List M, f (p ++ w) = f (p ++ v) by simpa using this []
  induction e with
  | nil => exact fun _ => rfl
  | cons a _ ih => intro p; simpa using ih (p ++ [a])
  | swap a b q => intro p; simpa only [one_mul] using h p b a q
  | trans _ _ h₁ h₂ => exact fun p => (h₁ p).trans (h₂ p)

theorem product_perm {f g : List M → ℂ} {ε : ℂ} (he : star ε * ε = 1)
    (hf : Exchange ε f) (hg : Exchange ε g) {w v : List M} (e : w.Perm v) :
    star (f w) * g w = star (f v) * g v := by
  apply perm (f := fun u => star (f u) * g u) _ e
  intro p a b q
  dsimp only
  rw [hf p a b q, hg p a b q, star_mul, mul_comm (star (f _)) (star ε), mul_mul_mul_comm, he]

/-- One representative per allowed multiset, and the exchange phase.
For fermions a repeated letter has zero amplitude in the whole subspace. -/
structure Family (M J : Type*) (ε : ℂ) where
  word : J → List M
  unique : ∀ i j, (word i).Perm (word j) → i = j
  covers : ∀ w : List M, (∃ i, w.Perm (word i)) ∨ ∀ f, Exchange ε f → f w = 0
  sign : List M → ℂ
  swap : Exchange ε sign
  unit : ∀ i, star (sign (word i)) * sign (word i) = 1
  phase : star ε * ε = 1

variable {ε : ℂ} (D : Family M J ε) [DecidableEq M]

def orbit (i : J) := (D.word i).permutations.toFinset

theorem mem {w : List M} {i : J} : w ∈ orbit D i ↔ w.Perm (D.word i) := by
  simp [orbit, List.mem_permutations]

theorem nonempty (i : J) : (orbit D i).Nonempty :=
  ⟨D.word i,(mem D).mpr (List.Perm.refl _)⟩

def raw (i : J) : Full M := ∑ w ∈ orbit D i, ket w (D.sign w)

theorem amplitude (i : J) (w : List M) :
    raw D i w = if w ∈ orbit D i then D.sign w else 0 := by
  rw [raw, lp.coeFn_sum, Finset.sum_apply]
  simp [ket, lp.single_apply, Pi.single_apply]

theorem belongs (i : J) : raw D i ∈ sector M ε := by
  intro p a b q
  have e : (p ++ a :: b :: q) ∈ orbit D i ↔ (p ++ b :: a :: q) ∈ orbit D i := by
    rw [mem, mem]
    have h := (List.Perm.swap b a q).append_left p
    exact ⟨fun t => h.symm.trans t, fun t => h.trans t⟩
  simp only [amplitude,e]
  split_ifs
  · exact D.swap _ _ _ _
  · rw [mul_zero]

theorem coefficient (i : J) (x : Full M) (hx : Exchange ε x) :
    ⟪raw D i, x⟫_ℂ =
    (orbit D i).card * (star (D.sign (D.word i)) * x (D.word i)) := by
  rw [raw, sum_inner]
  calc
    _ = ∑ _w ∈ orbit D i, star (D.sign (D.word i)) * x (D.word i) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [ket, lp.inner_single_left, RCLike.inner_apply, mul_comm]
      exact product_perm D.phase D.swap hx ((mem D).mp hw)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem raw_inner [DecidableEq J] (i j : J) :
    ⟪raw D i,raw D j⟫_ℂ = if i = j then ↑(orbit D i).card else 0 := by
  rw [coefficient D i _ (belongs D j), amplitude]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left ((mem D).mpr (List.Perm.refl _)), D.unit, mul_one, ite_eq_left rfl]
  · rw [ite_eq_right (fun h' => h (D.unique i j ((mem D).mp h'))), mul_zero, mul_zero, ite_eq_right h]

def scale (i : J) : ℂ := ↑(Real.sqrt (orbit D i).card)

theorem scale_sq (i : J) : scale D i ^ 2 = (orbit D i).card := by
  unfold scale
  rw [← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_natCast]

theorem scale_ne (i : J) : scale D i ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (nonempty D i)))).ne'

def vector (i : J) : sector M ε :=
  ⟨(scale D i)⁻¹ • raw D i, (sector M ε).smul_mem _ (belongs D i)⟩

theorem orthonormal : Orthonormal ℂ (vector D) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  change ⟪(scale D i)⁻¹ • raw D i, (scale D j)⁻¹ • raw D j⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, raw_inner, conj_inv,
    show starRingEnd ℂ (scale D i) = scale D i from conj_ofReal _]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, ← scale_sq, sq, ← mul_assoc, ← mul_inv,
      inv_mul_cancel₀ (mul_ne_zero (scale_ne D i) (scale_ne D i))]
  · simp [h]

open Submodule in
theorem complete : (span ℂ (Set.range (vector D)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have z (i : J) : star (D.sign (D.word i)) * x.val (D.word i) = 0 := by
    have h := (mem_orthogonal _ _).mp hx (vector D i) (subset_span ⟨i,rfl⟩)
    change ⟪(scale D i)⁻¹ • raw D i,x.val⟫_ℂ = 0 at h
    rw [inner_smul_left, coefficient D i _ x.property] at h
    have c : ((orbit D i).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (nonempty D i)).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      ((map_ne_zero _).mpr (inv_ne_zero (scale_ne D i))))).resolve_left c
  change x = 0
  apply Subtype.ext
  apply lp.ext
  funext w
  change x.val w = 0
  rcases D.covers w with ⟨i,e⟩|h
  · have u : star (D.sign w) * D.sign w = 1 :=
      (product_perm D.phase D.swap D.swap e).trans (D.unit i)
    have h := (product_perm D.phase D.swap (show Exchange ε x.val from x.property) e).trans (z i)
    exact (mul_eq_zero.mp h).resolve_left (left_ne_zero_of_mul_eq_one u)
  · exact h x.val x.property

/-- The list model and the ℓ² occupation model are unitarily equivalent. -/
def basis : HilbertBasis J ℂ (sector M ε) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal D) (complete D)

theorem basis_apply (i : J) : basis D i = vector D i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal D) (complete D)) i

def states : Space J ≃ₗᵢ[ℂ] sector M ε := (basis D).repr.symm

theorem states_ket [DecidableEq J] (i : J) : states D (ket i 1) = vector D i :=
  ((basis D).repr_symm_single i).trans (basis_apply D i)

end
end Theory.ExchangeSpace
