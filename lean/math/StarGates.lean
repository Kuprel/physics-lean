import math.RegisterModel

/-!
# One common site suffices

Equip only pairs (o,j) with two-site operations. Exchange o with i,
use the operation on (o,j), then undo the exchange. This avoids any
compatibility assumption on the coordinate conventions of pairs (i,j).
-/
namespace Theory.StarGates
open Matrix ManyBitPauli ManyBits RegisterPair PairWigner UnitaryActions
open scoped Kronecker
noncomputable section

variable {m : ℕ} {i j o : Fin m}

def flipGate : Mat := Matrix.of fun a b => if a.swap = b then 1 else 0

theorem flip_unitary : flipGateᴴ * flipGate = 1 := by
  ext a b
  have h (p q : Index) : p.swap = q ↔ p = q.swap := by
    rw [← Prod.swap_inj (p := p.swap) (q := q),Prod.swap_swap]
  simp [flipGate,Matrix.mul_apply,Matrix.one_apply,h]
  exact if_congr eq_comm rfl rfl

theorem entry (h : i ≠ j) (U : Mat) (x y : Bits m) :
    onPair h U x y = if ∀ k, k ≠ i → k ≠ j → x k = y k then
      U (x i,x j) (y i,y j) else 0 := by
  let r (z : Bits m) : Rest i j := fun k => z k
  have he : r x = r y ↔ ∀ k, k ≠ i → k ≠ j → x k = y k :=
    ⟨fun e k hi hj => congrFun e ⟨k,hi,hj⟩,fun e => funext fun k =>
      e _ k.property.1 k.property.2⟩
  change U (x i,x j) (y i,y j) * (1 : Matrix (Rest i j) (Rest i j) ℂ) (r x) (r y) = _
  simp only [Matrix.one_apply,he,mul_ite,mul_one,mul_zero]

def rewired (o i : Fin m) (x : Bits m) : Bits m := fun k => x (Equiv.swap o i k)

theorem wire_entry (h : o ≠ i) (x y : Bits m) :
    onPair h flipGate x y = if rewired o i x = y then 1 else 0 := by
  have e : rewired o i x = y ↔
      (∀ k, k ≠ o → k ≠ i → x k = y k) ∧ (x i,x o) = (y o,y i) := by
    constructor
    · rintro rfl
      refine ⟨fun k hk hl => ?_,?_⟩
      · simp [rewired,Equiv.swap_apply_of_ne_of_ne hk hl]
      · simp [rewired]
    · rintro ⟨ha,he⟩
      funext k
      by_cases hk : k = o
      · simpa [hk,rewired] using congrArg Prod.fst he
      by_cases hl : k = i
      · simpa [hl,rewired] using congrArg Prod.snd he
      simpa [rewired,Equiv.swap_apply_of_ne_of_ne hk hl] using ha k hk hl
  simp only [entry,e,flipGate,of_apply,Prod.swap_prod_mk,ite_and]

theorem wire_conj (h : o ≠ i) (W : Register m) (x y : Bits m) :
    (onPair h flipGate * W * onPair h flipGate) x y = W (rewired o i x) (rewired o i y) := by
  have he (z : Bits m) : rewired o i z = y ↔ z = rewired o i y := by
    have hf (v : Bits m) : rewired o i (rewired o i v) = v := by funext; simp [rewired]
    exact ⟨fun a => (hf z).symm.trans (congrArg _ a),fun a => a ▸ hf y⟩
  simp only [Matrix.mul_apply,wire_entry,he,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem route (h : o ≠ i) (k : o ≠ j) (l : i ≠ j) (U : Mat) :
    onPair h flipGate * onPair k U * onPair h flipGate = onPair l U := by
  ext x y
  have eq : (∀ a, a ≠ o → a ≠ j → rewired o i x a = rewired o i y a) ↔
      ∀ a, a ≠ i → a ≠ j → x a = y a := by
    constructor
    · intro e a ha hb
      by_cases hc : a = o
      · simpa [hc,rewired] using e i h.symm l
      simpa [rewired,Equiv.swap_apply_of_ne_of_ne hc ha] using e a hc hb
    · intro e a ha hb
      by_cases hc : a = i
      · simpa [hc,rewired] using e o h k
      simpa [rewired,Equiv.swap_apply_of_ne_of_ne ha hc] using e a hc hb
  simp only [wire_conj,entry,eq]
  simp [rewired,Equiv.swap_apply_of_ne_of_ne k.symm l.symm]

theorem reverse (h : i ≠ j) (U : Mat) :
    onPair h U = onPair h.symm (U.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
  ext x y
  rw [entry,entry]
  simp only [submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk]
  congr 1
  exact propext ⟨fun e a hj hi => e a hi hj,fun e a hi hj => e a hj hi⟩

theorem all_pairs {S : Set (Register m)} {G : Set (Register m → Register m)}
    (hg : Laws S G) (o : Fin m)
    (hs : ∀ j, ∀ h : o ≠ j, ∀ U : Mat, Uᴴ * U = 1 → Implements S G (onPair h U)) :
    PairLocality S G := by
  intro i j h U hu
  by_cases hi : o = i
  · subst i; exact hs j h U hu
  by_cases hj : o = j
  · subst j
    rw [reverse h]
    apply hs i h.symm
    rw [conjTranspose_submatrix,submatrix_mul_equiv,hu,submatrix_one_equiv]
  let G' := gates S G hg.one hg.comp
  have hf : onPair hi flipGate ∈ G' :=
    ⟨onPair_unitary hi flip_unitary,hg.moves (hs _ hi _ flip_unitary),hs _ hi _ flip_unitary⟩
  have hv : onPair hj U ∈ G' := ⟨onPair_unitary hj hu,hg.moves (hs _ hj _ hu),hs _ hj _ hu⟩
  rw [← route hi hj h]
  exact (G'.mul_mem (G'.mul_mem hf hv) hf).2.2

end
end Theory.StarGates
