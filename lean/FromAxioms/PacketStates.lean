import FromAxioms.PacketCode

/-!
# A pure radiation state with exactly thermal small marginals

The isometry adds amplitudes, including all cross terms in a partial
trace. Injectivity on the traced-out packets kills every cross term.
This permits the classical mask count in PacketCode to determine the
whole reduced density matrix for an arbitrary coherent input.
-/
namespace FromAxioms.PacketStates
open Matrix Finset Real Shannon Thermal PacketCode
open scoped ComplexOrder
noncomputable section

variable {W I : Type} [Fintype I] [Fintype W] [DecidableEq W]

def place (c : I → W) (a : I → ℂ) (w : W) : ℂ :=
  ∑ i, if c i = w then a i else 0

private theorem pair (c : I → W) (a b : I → ℂ) (f : W → W → ℂ) :
    (∑ w, ∑ z, place c a w * star (place c b z) * f w z) =
      ∑ i, ∑ j, a i * star (b j) * f (c i) (c j) := by
  have step (w : W) : (∑ z, place c a w * star (place c b z) * f w z) =
      place c a w * ∑ j, star (b j) * f w (c j) := by
    simp only [mul_assoc,← mul_sum]
    congr 1
    simp only [place,star_sum,sum_mul]
    rw [sum_comm]
    simp [apply_ite (starRingEnd ℂ)]
  simp_rw [step]
  simp only [place,sum_mul]
  rw [sum_comm]
  simp [mul_sum,mul_assoc]

private theorem orthogonal (c : I → W) (hc : Function.Injective c) (a b : I → ℂ) :
    place c a ⬝ᵥ star (place c b) = a ⬝ᵥ star b := by
  classical
  simpa [dotProduct,hc.eq_iff] using pair c a b (fun w z => if w = z then 1 else 0)

def pureState (v : W → ℂ) := vecMulVec v (star v)

theorem pure_entropy {v : W → ℂ} (hv : v ⬝ᵥ star v = 1) :
    (pureState v).PosSemidef ∧ (pureState v).trace = 1 ∧ vonNeumann 1 (pureState v) = 0 := by
  have hp : (pureState v).PosSemidef := posSemidef_vecMulVec_self_star _
  have hi : IsIdempotentElem (pureState v) := by
    unfold IsIdempotentElem pureState
    rw [vecMulVec_mul_vecMulVec,dotProduct_comm,hv,one_smul]
  refine ⟨hp,(trace_vecMulVec _ _).trans hv,?_⟩
  rw [vonNeumann_eq_shannon _ hp,shannon]
  have hs := IsIdempotentElem.spectrum_subset ℂ hi
  suffices h : (∑ i, hp.isHermitian.eigenvalues i * log (hp.isHermitian.eigenvalues i)) = 0 by
    rw [h,mul_zero]
  apply sum_eq_zero
  intro i _
  have he : (hp.isHermitian.eigenvalues i : ℂ) ∈ spectrum ℂ (pureState v) := by
    rw [hp.isHermitian.spectrum_eq_image_range]
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  have h := hs he
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Complex.ofReal_eq_zero,
    Complex.ofReal_eq_one] at h
  rcases h with h|h <;> simp [h]

variable {P A D R : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    [Fintype D] [Fintype R]

def paths (R : Type) [Fintype R] (ψ : D → ℂ) (z : D × R) : ℂ :=
  ψ z.1 / (√(Fintype.card R) : ℂ)

def encode (c : D → R → P → A) : (D → ℂ) →ₗ[ℂ] ((P → A) → ℂ) where
  toFun ψ := place (Function.uncurry c) (paths R ψ)
  map_add' u v := by
    funext w
    simp [place,paths,add_div,ite_add_zero,sum_add_distrib]
  map_smul' r u := by
    funext w
    simp [place,paths,mul_sum,mul_div_assoc]

omit [Fintype D] in
private theorem factors (ψ φ : D → ℂ) (i : D) (r : R) :
    paths R ψ (i,r) * star (paths R φ (i,r)) =
      ψ i * star (φ i) / Fintype.card R := by
  simp [paths,div_mul_div_comm,← sq,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem inner [Nonempty R] (c : D → R → P → A) (hc : Function.Injective (Function.uncurry c))
    (ψ φ : D → ℂ) : encode c ψ ⬝ᵥ star (encode c φ) = ψ ⬝ᵥ star φ := by
  refine (orthogonal _ hc (paths R ψ) (paths R φ)).trans ?_
  rw [dotProduct,Fintype.sum_prod_type]
  simp only [Pi.star_apply,factors,sum_const,card_univ,nsmul_eq_mul]
  have hp : (Fintype.card R : ℂ) ≠ 0 := by positivity
  simp [mul_div_cancel₀ _ hp,dotProduct]

def read (s : Finset P) (w : P → A) (j : s) := w j

/-- Partial trace written in packet coordinates. Retain the matrix
entries labelled by a and b, summing only equal complementary words. -/
def reduce (s : Finset P) (ρ : Matrix (P → A) (P → A) ℂ) : Matrix (s → A) (s → A) ℂ :=
  .of fun a b => ∑ w, ∑ z, ρ w z *
    (if read s w = a ∧ read s z = b ∧ read sᶜ w = read sᶜ z then 1 else 0)

variable (s : Finset P)

private theorem reduced_entry (c : D → R → P → A)
    (hc : Function.Injective (fun i => read sᶜ (Function.uncurry c i)))
    (ψ : D → ℂ) (a b : s → A) :
    reduce s (pureState (encode c ψ)) a b =
      ∑ i : D × R, paths R ψ i * star (paths R ψ i) *
        if read s (Function.uncurry c i) = a ∧ a = b then 1 else 0 := by
  let f := fun w z : P → A =>
    if read s w = a ∧ read s z = b ∧ read sᶜ w = read sᶜ z then (1:ℂ) else 0
  refine (pair (Function.uncurry c) (paths R ψ) (paths R ψ) f).trans ?_
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · unfold f
    by_cases he : read s (Function.uncurry c i) = a <;> simp [he]
  · intro j _ hj
    have h : read sᶜ (Function.uncurry c i) ≠ read sᶜ (Function.uncurry c j) :=
      fun he => hj (hc he).symm
    simp [f,h]
  · simp

theorem local_state (c : D → R → P → A)
    (hc : Function.Injective (fun i => read sᶜ (Function.uncurry c i)))
    (q : (s → A) → ℝ)
    (hq : ∀ (i : D) (a : s → A),
      (∑ r : R, if read s (c i r) = a then (1:ℝ) else 0) / Fintype.card R = q a)
    (ψ : D → ℂ) (hψ : ψ ⬝ᵥ star ψ = 1) :
    reduce s (pureState (encode c ψ)) = diagonal (fun a => (q a : ℂ)) := by
  ext a b
  rw [reduced_entry s c hc,diagonal_apply]
  by_cases he : a = b
  · subst b
    rw [if_pos rfl,Fintype.sum_prod_type]
    calc
      _ = ∑ i, ψ i * star (ψ i) * (q a : ℂ) := by
        apply sum_congr rfl
        intro i _
        rw [← hq i a]
        push_cast
        simp only [and_true,Function.uncurry,factors,← mul_sum,apply_ite Complex.ofReal,
          Complex.ofReal_one,Complex.ofReal_zero]
        ring
      _ = _ := by rw [← sum_mul,show ∑ i, ψ i * star (ψ i) = 1 from hψ,one_mul]
  · simp [he]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (x : P ↪ F) (e : D ↪ F) (out : F → A)
    (hsq : ∀ a b, out a = out b → a^2 = b^2) (hlen : 3*n+5 ≤ Fintype.card P)

include hsq hlen

theorem isometry (ψ φ : D → ℂ) :
    let V := encode (R := Mask F n) (word x e out)
    V ψ ⬝ᵥ star (V φ) = ψ ⬝ᵥ star φ := by
  apply inner
  intro i j h
  exact Prod.ext_iff.mpr (PacketCode.distance x e out hsq hlen ∅ (by simp)
    (r := i.2) (u := j.2) (m := i.1) (l := j.1) (fun y _ => congrFun h y))

theorem thermal_packets (hx : ∀ j, x j ≠ 0) (ho : Function.Surjective out)
    (T : P → ℝ) (ht : ∀ j, 0 < T j) (ψ : D → ℂ) (hψ : ψ ⬝ᵥ star ψ = 1) (hs : s.card ≤ n) :
    reduce s (pureState (encode (R := Mask F n) (word x e out) ψ)) =
      diagonal (fun a : s → A => Complex.ofReal (∏ j : s, gibbs (energy out (T j)) 1 (T j) (a j))) := by
  refine local_state s _ ?_ (fun a => ∏ j : s, gibbs (energy out (T j)) 1 (T j) (a j)) ?_ ψ hψ
  · intro i j he
    exact Prod.ext_iff.mpr (PacketCode.distance x e out hsq hlen s hs
      (r := i.2) (u := j.2) (m := i.1) (l := j.1)
      (fun y hy => congrFun he ⟨y,mem_compl.mpr hy⟩))
  · exact fun i a => marginal x e out hx ho T ht i s hs a

end
end FromAxioms.PacketStates
