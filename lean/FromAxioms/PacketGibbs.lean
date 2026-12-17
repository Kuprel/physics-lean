import FromAxioms.PacketPolynomial

/-!
# Exact products of finite Gibbs states

Include an energy label in each packet. A polynomial share encodes the
input together with the *whole* energy string. This allows unequal Gibbs
weights with no extra system left over to purify them. A packet has one
copy of the field alphabet at each energy. The general construction does
not impose energy conservation. The single-shell specialization will.
-/

namespace FromAxioms.PacketGibbs
open Matrix PacketCode PacketPolynomial
open scoped ComplexOrder
noncomputable section

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- Product in the joint energy eigenbasis, with one temperature per packet. -/
def product (E : Fin n → B → ℝ) (T : Fin n → ℝ) (s : Finset (Fin n)) :
    Matrix (View s B) (View s B) ℂ :=
  diagonal fun y => ((∏ i : ↥s, Thermal.gibbs (E i) 1 (T i) (y i) : ℝ) : ℂ)

theorem product_entry (E : Fin n → B → ℝ) (T : Fin n → ℝ) (s : Finset (Fin n))
    (y z : View s B) :
    product E T s y z = ∏ i : ↥s, Thermal.density (E i) 1 (T i) (y i) (z i) := by
  simp [product, Thermal.density, diagonal_apply, Finset.prod_ite_zero, funext_iff]

theorem product_state [Nonempty B] (E : Fin n → B → ℝ) (T : Fin n → ℝ)
    (s : Finset (Fin n)) : (product E T s).PosSemidef ∧ (product E T s).trace = 1 := by
  refine ⟨TraceDistance.real_diagonal_pos (fun _ => Finset.prod_nonneg fun _ _ =>
    (Thermal.gibbs_pos _ _ _ _).le), ?_⟩
  rw [product, trace_diagonal, ← Complex.ofReal_sum,
    ← Fintype.prod_sum (fun i : ↥s => Thermal.gibbs (E i) 1 (T i))]
  simp [Thermal.gibbs_sum]

variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]
variable (E : Fin n → L → ℝ) (T : Fin n → ℝ)

def weight (t : Fin n → L) : ℝ := ∏ i, Thermal.gibbs (E i) 1 (T i) (t i)

private theorem restrict_weight (s : Finset (Fin n)) (y : View s L) :
    (∑ t : Fin n → L, if (fun i : ↥s => t i) = y then weight E T t else 0) =
      ∏ i : ↥s, Thermal.gibbs (E i) 1 (T i) (y i) := by
  let e := PacketCode.split (B := L) s
  let a (v : View s L) := ∏ i : ↥s, Thermal.gibbs (E i) 1 (T i) (v i)
  let b (w : {i // i ∉ s} → L) := ∏ i : {i // i ∉ s}, Thermal.gibbs (E i) 1 (T i) (w i)
  have total : ∑ w, b w = 1 := by
    unfold b
    rw [← Fintype.prod_sum (fun i : {i // i ∉ s} => Thermal.gibbs (E i) 1 (T i))]
    simp [Thermal.gibbs_sum]
  calc
    _ = ∑ z : View s L × ({i // i ∉ s} → L), if z.1 = y then a z.1 * b z.2 else 0 := by
      refine Fintype.sum_equiv e _ _ fun t => ?_
      have eq : weight E T t = a (e t).1 * b (e t).2 := by
        unfold weight a b
        convert! (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)
          (fun i => Thermal.gibbs (E i) 1 (T i) (t i))).symm using 2
        congr 1
        ext i
        simp
      rw [eq]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp [← Finset.mul_sum, total, a]

variable {I F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- One field symbol labels the pair of message and energy string. -/
def words (x : Fin n ↪ F) (label : I × (Fin n → L) ↪ F)
    (a : I) (z : (Fin n → L) × Mask F m) (i : Fin n) : L × F :=
  (z.1 i, share x (label (a,z.1)) z.2 i)

def probability (z : (Fin n → L) × Mask F m) :=
  weight E T z.1 * (Fintype.card (Mask F m) : ℝ)⁻¹

variable (x : Fin n ↪ F) (label : I × (Fin n → L) ↪ F)

omit [DecidableEq L] [Fintype L] [Nonempty L] [Fintype F] [DecidableEq F] in
theorem decode (s : Finset (Fin n)) (hs : m < n - s.card) :
    Recovers (words (m := m) x label) s := by
  rintro a b ⟨t,u⟩ ⟨w,v⟩ h
  obtain ⟨ht, rfl⟩ := recover x s hs (label (a,t)) (label (b,w)) u v
    (fun i hi => congrArg Prod.snd (h i hi))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (label.injective ht)
  exact ⟨rfl,rfl⟩

omit [DecidableEq L] [Nonempty L] [Field F] [DecidableEq F] in
private theorem degenerate (f : L → ℝ) (t : ℝ) (y : L × F) :
    Thermal.gibbs (fun z : L × F => f z.1) 1 t y =
      Thermal.gibbs f 1 t y.1 * (Fintype.card F : ℝ)⁻¹ := by
  simp [Thermal.gibbs, Thermal.partition, Fintype.sum_prod_type_right, div_eq_mul_inv,
    mul_comm, mul_left_comm]

theorem readings (hx : ∀ i, x i ≠ 0) (s : Finset (Fin n)) (hs : s.card ≤ m) (a : I)
    (y : View s (L × F)) :
    law (words (m := m) x label) (probability E T) s a y =
      ∏ i : ↥s, Thermal.gibbs (fun z : L × F => E i z.1) 1 (T i) (y i) := by
  let r := fun i => (y i).1
  let w := fun i => (y i).2
  have he (t : Fin n → L) (u : Mask F m) :
      (fun i : ↥s => words x label a (t,u) i) = y ↔
      (fun i : ↥s => t i) = r ∧ (fun i : ↥s => share x (label (a,t)) u i) = w := by
    simp [funext_iff, Prod.ext_iff, words, r, w, forall_and]
  rw [law, Fintype.sum_prod_type]
  calc
    _ = ∑ t : Fin n → L, (if (fun i : ↥s => t i) = r then weight E T t else 0) *
          (Fintype.card (View s F) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← uniform x hx s hs (label (a,t)) w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : (fun i : ↥s => t i) = r <;> simp [he, probability, h, mul_ite]
    _ = _ := by
      rw [← Finset.sum_mul, restrict_weight]
      simp_rw [degenerate, Finset.prod_mul_distrib]
      simp [View, r]

variable [Fintype I] [DecidableEq I]

/-- Exact thermal marginals for every input and all small subsets at once. -/
theorem code (hx : ∀ i, x i ≠ 0) (hm : 2*m < n) :
    let V := encoder (words (m := m) x label) (probability E T)
    Vᴴ * V = 1 ∧ ∀ s : Finset (Fin n), s.card ≤ m → ∀ ρ : Matrix I I ℂ,
      ρ.trace = 1 → marginal s (V * ρ * Vᴴ) = product (fun i z => E i z.1) T s := by
  have hp : ∀ z : (Fin n → L) × Mask F m, 0 ≤ probability E T z := by
    intro z
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => (Thermal.gibbs_pos _ _ _ _).le)
      (by positivity)
  have ht : ∑ z : (Fin n → L) × Mask F m, probability E T z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [probability, ← Finset.mul_sum]
    have hw : ∑ t, weight E T t = 1 := by
      unfold weight
      rw [← Fintype.prod_sum (fun i => Thermal.gibbs (E i) 1 (T i))]
      simp [Thermal.gibbs_sum]
    simp [Fintype.card_ne_zero, hw]
  refine ⟨isometry _ _ (decode x label ∅ (by simp; omega)) hp ht, ?_⟩
  intro s hs ρ hρ
  exact reduction _ _ s (decode x label s (by omega)) hp _
    (fun a => funext (readings E T x label hx s hs a)) ρ hρ

end
end FromAxioms.PacketGibbs
