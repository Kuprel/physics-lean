import FromAxioms.ErasureRate

/-!
# Coherent encodings with a uniform auxiliary register

For each message superpose the words indexed by a mask in L with
equal amplitudes. At a good cut the surviving symbols distinguish
all message-mask pairs. A permutation of the mask, chosen separately
for each message, makes the erased symbols independent of the message.
The decoder performs that permutation coherently.
-/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]
variable {L : Type} [Fintype L] [DecidableEq L] [DecidableEq K]
open Complex

def Good (f : K × L → N → Q) (s : N → Bool) : Prop :=
  Function.Injective (fun p => cut s false (f p)) ∧
    ∃ (π : K → Equiv.Perm L) (g : L → Wires Q s true),
      ∀ k l, cut s true (f (k,π k l)) = g l

def weight (L : Type) [Fintype L] : ℂ := 1 / (Real.sqrt (Fintype.card L) : ℂ)

omit [DecidableEq L] in
theorem weight_sq [Nonempty L] : normSq (weight L) = 1/(Fintype.card L : ℝ) := by
  simp only [weight,Complex.normSq_div,Complex.normSq_one,Complex.normSq_ofReal,
    ← sq,Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Isometry induced by an injection of basis labels. -/
def embed {A B : Type} [DecidableEq B] (f : A → B) : Matrix B A ℂ :=
  Matrix.of fun b a => if b = f a then 1 else 0

theorem embed_iso {A B : Type} [Fintype B] [DecidableEq B] [DecidableEq A]
    {f : A → B} (h : Function.Injective f) : (embed f)ᴴ * embed f = 1 := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (f b)]
  · simp [embed,h.eq_iff,one_apply,eq_comm]
  · intro y _ hy
    simp [embed,hy]
  · simp

def encoded (f : K × L → N → Q) : Matrix (Unit × (N → Q)) K ℂ :=
  Matrix.of fun x k => ∑ l, if x.2 = f (k,l) then weight L else 0

theorem masked_iso [Nonempty L] {f : K × L → N → Q} (hf : Function.Injective f) :
    (encoded f)ᴴ * encoded f = 1 := by
  let J := embed (fun z : K × L => ((),f z))
  let H : Matrix (K × L) K ℂ := Matrix.of fun x k => if x.1 = k then weight L else 0
  have hj : Jᴴ * J = 1 := embed_iso (fun _ _ h => hf (congrArg Prod.snd h))
  have he : encoded f = J * H := by
    ext ⟨x,y⟩ k
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single k]
    · simp [J,H,embed,encoded]
    · intro j _ hj
      simp [H,hj]
    · simp
  have hw : star (weight L) * weight L = (1:ℂ)/Fintype.card L := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,weight_sq]
    push_cast
    rfl
  rw [he,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,hj,Matrix.one_mul]
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · by_cases h : b = a
    · subst b
      simp only [H,of_apply,conjTranspose_apply,if_true,hw,one_apply_eq]
      simp [div_eq_mul_inv,(Fintype.card_pos (α := L)).ne']
    · simp [H,h,Ne.symm h]
  · intro i _ hi
    simp [H,hi]
  · simp

omit [DecidableEq L] [DecidableEq K] in
private theorem extend {B : Type} [Nonempty K] (h : K × L → B) (hh : Function.Injective h) :
    ∃ u : B → K × (L ⊕ B), Function.Injective u ∧ ∀ k l, u (h (k,l)) = (k,Sum.inl l) := by
  obtain ⟨q⟩ := ‹Nonempty K›
  let u : B → K × (L ⊕ B) :=
    Function.extend h (fun x => (x.1,Sum.inl x.2)) (fun b => (q,Sum.inr b))
  have he (p : K × L) : u (h p) = (p.1,Sum.inl p.2) := hh.extend_apply _ _ _
  refine ⟨u,?_,fun k l => he (k,l)⟩
  let inv := fun z : K × (L ⊕ B) => Sum.elim (fun l => h (z.1,l)) id z.2
  suffices Function.LeftInverse inv u from this.injective
  intro b
  by_cases hb : ∃ p, h p = b
  · obtain ⟨p,rfl⟩ := hb
    rw [he]
    rfl
  · unfold u
    rw [Function.extend_apply' _ _ _ hb]
    rfl

variable {s : N → Bool}

private def aux (g : L → Wires Q s true) (a : Unit × Wires Q s true)
    (z : L ⊕ Wires Q s false) :=
  match z with
  | .inl l => if a.2 = g l then weight L else 0
  | .inr _ => 0

omit [DecidableEq L] in
private theorem aux_bound [Nonempty L] (g : L → Wires Q s true) :
    (∑ a, ∑ z, normSq (aux g a z)) ≤ 1 := by
  rw [Finset.sum_comm,Fintype.sum_sum_type]
  have he (l : L) : (∑ a, normSq (aux g a (.inl l))) = 1/(Fintype.card L:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [aux,apply_ite,weight_sq]
  simp only [he]
  simp [aux,div_eq_mul_inv,(Fintype.card_pos (α := L)).ne']

private theorem send_basis {B M : Type} [Fintype B] [DecidableEq B] [DecidableEq M]
    (u : B → M) (b : B) (c : ℂ) (m : M) :
    (∑ j, embed u m j * (if j = b then c else 0)) = if m = u b then c else 0 := by
  simp [embed]

omit [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q] in
private theorem factor_word (s : N → Bool) (a : Unit × Wires Q s true)
    (b : Wires Q s false) (w : N → Q) :
    ((parts Unit Q s).symm (a,b)).2 = w ↔ a.2 = cut s true w ∧ b = cut s false w := by
  change (divide s Q).symm (a.2,b) = w ↔ _
  rw [Equiv.symm_apply_eq]
  exact Prod.mk.injEq .. |>.to_iff

/-- A single coherent permutation restores all superpositions. -/
theorem good_read [Nonempty L] [Nonempty K] {f : K × L → N → Q} (h : Good f s) :
    ∃ r : Read K Unit Q s, r.loss (encoded f) = 0 := by
  obtain ⟨hi,π,g,hg⟩ := h
  let w : K × L → Wires Q s false := fun z => cut s false (f (z.1,π z.1 z.2))
  have hw : Function.Injective w := by
    rintro ⟨k,l⟩ ⟨k',l'⟩ h
    have he : (k,π k l) = (k',π k' l') := hi h
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    simp [((π k).injective he)]
  obtain ⟨u,hu,he⟩ := extend w hw
  let r : Read K Unit Q s :=
    { I := L ⊕ Wires Q s false
      U := embed u
      iso := embed_iso hu
      β := aux g
      small := aux_bound g }
  refine ⟨r,Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ =>
    Finset.sum_eq_zero fun z _ => ?_⟩
  apply Complex.normSq_eq_zero.mpr
  apply sub_eq_zero.mpr
  have hs (b : Wires Q s false) : slice (encoded f) s a k b =
      ∑ l, if b = w (k,l) then aux g a (.inl l) else 0 := by
    simp only [slice,encoded,of_apply]
    rw [← Equiv.sum_comp (π k)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [factor_word,hg,w,aux]
    split_ifs <;> grind
  let z' : K × (L ⊕ Wires Q s false) := z
  change (∑ b, embed u z' b * slice (encoded f) s a k b) =
    if k = z'.1 then aux g a z'.2 else 0
  simp only [hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [send_basis,he]
  obtain ⟨m,l|b⟩ := z'
  · by_cases hkm : k = m
    · subst m
      simp
    · simp [hkm,Ne.symm hkm]
  · simp [aux]

theorem failure [Nonempty K] {X : Matrix (Unit × (N → Q)) K ℂ} (hx : Xᴴ * X = 1)
    (s : N → Bool) : ∃ r : Read K Unit Q s, r.loss X = (Fintype.card K : ℝ) := by
  obtain ⟨k⟩ := ‹Nonempty K›
  let r : Read K Unit Q s :=
    { I := Wires Q s false
      U := embed (Prod.mk k)
      iso := embed_iso (fun _ _ e => (Prod.mk.inj e).2)
      β := fun _ _ => 0
      small := by simp }
  refine ⟨r,?_⟩
  have he (a : Unit × Wires Q s true) (j : K) (z : K × r.I) : r.ideal a j z = 0 :=
    by unfold Read.ideal; split <;> rfl
  rw [← encoded_mass hx]
  unfold Read.loss mass
  conv_rhs => rw [← Equiv.sum_comp (parts Unit Q s).symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [he,sub_zero]
  exact preserves r.iso (slice X s a j)

end
end FromAxioms.Erasure
