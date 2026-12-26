import math.CodeRecovery

/-!
# A five-qubit code for an error on any one site

Use the graph state of a pentagon and its translate by Z on all five
sites. A bit flip toggles the two neighboring graph labels and a phase
flip toggles the label at the affected site.
-/

namespace Theory.QuantumCode.Five
noncomputable section
open Matrix QuantumChannels
open scoped ComplexOrder Fin.CommRing

abbrev Bit := Fin 2
abbrev Site := Fin 5
abbrev Word := Site → Bit

def sign (a : Bit) : ℂ := if a = 0 then 1 else -1

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> norm_num [sign]

@[simp] theorem sign_star (a : Bit) : star (sign a) = sign a := by
  unfold sign
  split <;> simp
@[simp] theorem sign_sq (a : Bit) : sign a * sign a = 1 := by
  unfold sign
  split <;> simp

def dot (u v : Word) : Bit := ∑ i, u i * v i
def phase (x : Word) : Bit := ∑ i, x i * x (i+1)
def adj (v : Word) : Word := fun i => v (i-1) + v (i+1)
def basis (u x : Word) := sign (phase x + dot u x) / (Real.sqrt 32 : ℂ)

theorem dot_add (u v x : Word) : dot (u+v) x = dot u x + dot v x := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_add_right (u v x : Word) : dot u (v+x) = dot u v + dot u x := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem dot_single (u : Word) (i : Site) (b : Bit) :
    dot u (Pi.single i b) = u i * b := by
  simp [dot,Pi.single_apply]

theorem translate (x v : Word) :
    phase (x+v) = phase x + phase v + dot (adj v) x := by
  have hs : (∑ i : Site, v (i-1)*x i) = ∑ i : Site, v i*x (i+1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Site)) (fun i => v (i-1)*x i)]
    simp
  simp only [phase,dot,adj,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,hs]
  simp only [mul_comm (x _) (v _)]
  abel

private theorem negative_translate {α : Type*} [Fintype α] [AddGroup α]
    (f : α → ℂ) (v : α) (h : ∀ x, f (x+v) = -f x) : ∑ x, f x = 0 := by
  have he := Equiv.sum_comp (Equiv.addRight v) f
  change ∑ x, f (x+v) = ∑ x, f x at he
  simp_rw [h,Finset.sum_neg_distrib] at he
  linear_combination -he/2

private theorem cancellation {u v : Word} (h : u ≠ v) :
    ∑ x, sign (dot u x) * sign (dot v x) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! he
    exact h (funext he)
  have hs (a b : Bit) (hn : a ≠ b) : sign a * sign b = -1 := by
    fin_cases a <;> fin_cases b <;> simp [sign] at hn ⊢
  let f (x : Word) := sign (dot u x) * sign (dot v x)
  have ht (x : Word) : f (x + Pi.single i 1) = -f x := by
    simp only [f,dot_add_right,dot_single,mul_one,sign_add]
    rw [mul_mul_mul_comm,hs _ _ hi,mul_neg_one]
  exact negative_translate f _ ht

theorem orthogonal (u v : Word) :
    ∑ x, star (basis u x) * basis v x = if u = v then 1 else 0 := by
  have he (x : Word) : star (basis u x) * basis v x =
      (sign (dot u x) * sign (dot v x)) / 32 := by
    rw [basis,basis,star_div₀,sign_star,Complex.star_def,Complex.conj_ofReal,sign_add,sign_add]
    rw [div_mul_div_comm,mul_mul_mul_comm,sign_sq,one_mul,← sq,← Complex.ofReal_pow,
        Real.sq_sqrt (by norm_num)]
    norm_num
  simp_rw [he,← Finset.sum_div]
  split_ifs with h
  · subst v
    norm_num [Word,Site,Bit,Fintype.card_fun]
  · rw [cancellation h,zero_div]

end
end Theory.QuantumCode.Five

/-! ## Error labels for the five-cycle -/

namespace Theory.QuantumCode.Five
noncomputable section
open Matrix QuantumChannels
open scoped ComplexOrder Fin.CommRing

abbrev Label := Site × Bit × Bit

def tag (i : Site) (a b : Bit) : Word :=
  adj (Pi.single i a) + Pi.single i b

def label (p : Label) (l : Bit) : Word := tag p.1 p.2.1 p.2.2 + fun _ => l

/- The twenty indexed Pauli errors include five copies of the identity.
No two syndrome patterns are complementary. Equal patterns have equal
bit-flip components. This check uses only finite arithmetic in the kernel. -/
theorem patterns : ∀ (i j : Site) (a b c d : Bit),
    (∃ t, tag i a b t = tag j c d t) ∧
    ((∀ t, tag i a b t = tag j c d t) → a = c) := by
  decide +kernel

theorem separate (p q : Label) (l r : Bit) :
    label p l = label q r ↔ tag p.1 p.2.1 p.2.2 = tag q.1 q.2.1 q.2.2 ∧ l = r := by
  obtain ⟨i,a,b⟩ := p
  obtain ⟨j,c,d⟩ := q
  obtain ⟨t,ht⟩ := (patterns i j a b c d).1
  simp only [label]
  constructor
  · intro h
    have e : tag i a b t + l = tag j c d t + r := congrFun h t
    rw [ht] at e
    have hl := add_left_cancel e
    subst r
    exact ⟨add_right_cancel h,rfl⟩
  · rintro ⟨h,rfl⟩
    rw [h]

def encode : Matrix Word Bit ℂ := Matrix.of fun x l => basis (fun _ => l) x

theorem isometry : encodeᴴ * encode = 1 := by
  ext l r
  have ht : ((fun _ : Site => l) = (fun _ => r)) ↔ l = r :=
    ⟨fun h => congrFun h 0,by rintro rfl; rfl⟩
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa only [conjTranspose_apply,encode,of_apply,ht] using
    orthogonal (fun _ => l) (fun _ => r)

def pauli (p : Label) : Matrix Word Bit ℂ :=
  Matrix.of fun x l => sign (p.2.2 * x p.1) * encode (x + Pi.single p.1 p.2.1) l

private theorem no_loop (i : Site) (a : Bit) : phase (Pi.single i a) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = i
  · subst j
    have hn : i+1 ≠ i := by simp
    simp [hn]
  · simp [Pi.single_apply,h]

theorem shift (p : Label) (x : Word) (l : Bit) :
    pauli p x l = sign (l * p.2.1) * basis (label p l) x := by
  obtain ⟨i,a,b⟩ := p
  have hs : dot (Pi.single i b) x = b * x i := by simp [dot,Pi.single_apply]
  simp only [pauli,encode,of_apply,basis,translate,no_loop,dot_add_right,dot_single,label,
    tag,dot_add,hs,mul_div_assoc',← sign_add]
  congr 2
  abel

theorem criterion : ScalarBlocks pauli := by
  intro p q
  let u := tag p.1 p.2.1 p.2.2
  let v := tag q.1 q.2.1 q.2.2
  refine ⟨if u = v then 1 else 0,?_⟩
  ext l r
  have h :
      ((pauli p)ᴴ * pauli q) l r =
       sign (l * p.2.1) * sign (r * q.2.1) *
         (if label p l = label q r then 1 else 0) := by
    rw [Matrix.mul_apply,← orthogonal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [conjTranspose_apply,shift,shift,star_mul,sign_star]
    ring
  simp only [h,separate,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases eq : u = v
  · have ha : p.2.1 = q.2.1 := (patterns p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2).2 (congrFun eq)
    change sign _ * sign _ * (if u = v ∧ l = r then 1 else 0) = _
    by_cases hl : l = r
    · subst r
      simp [eq,ha]
    · simp [hl]
  · change sign _ * sign _ * (if u = v ∧ l = r then 1 else 0) = _
    simp [eq]

end
end Theory.QuantumCode.Five

/-! ## Unannounced errors on any one of the five qubits -/

namespace Theory.QuantumCode.Five
noncomputable section
open Matrix QuantumChannels
open scoped ComplexOrder Fin.CommRing

abbrev Gate := Matrix Bit Bit ℂ

/-- Act on site i and leave all other bits alone. -/
def site (i : Site) (K : Gate) : Matrix Word Word ℂ :=
  Matrix.of fun x y => ∑ b : Bit, if y = Function.update x i b then K (x i) b else 0

def agree (i : Site) (x y : Word) := ∀ j, j ≠ i → x j = y j

theorem entry (i : Site) (K : Gate) (x y : Word) [Decidable (agree i x y)] :
    site i K x y = if agree i x y then K (x i) (y i) else 0 := by
  have he (b : Bit) : y = Function.update x i b ↔ agree i x y ∧ y i = b := by
    constructor
    · rintro rfl
      exact ⟨fun j hj => by simp [hj],by simp⟩
    · rintro ⟨h,rfl⟩
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj,h j hj]
  by_cases h : agree i x y <;> simp [site,he,h,-Fin.sum_univ_two]

theorem action {k : Type*} (i : Site) (K : Gate) (B : Matrix Word k ℂ) (x : Word) (j : k) :
    (site i K * B) x j = ∑ b, K (x i) b * B (Function.update x i b) j := by
  simp only [Matrix.mul_apply,site,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem site_complete {ι : Type*} [Fintype ι] (i : Site) (K : ι → Gate)
    (ht : ∑ j, (K j)ᴴ * K j = 1) :
    ∑ j, (site i (K j))ᴴ * site i (K j) = 1 := by
  classical
  have hs (A : Gate) : (site i A)ᴴ = site i Aᴴ := by
    ext x y
    have he : agree i y x ↔ agree i x y :=
      ⟨fun h j hj => (h j hj).symm,fun h j hj => (h j hj).symm⟩
    by_cases h : agree i x y <;> simp [conjTranspose_apply,entry,he,h]
  ext x y
  have he (b : Bit) : agree i (Function.update x i b) y ↔ agree i x y :=
    ⟨fun h j hj => by simpa [hj] using h j hj,
     fun h j hj => by simpa [hj] using h j hj⟩
  rw [Matrix.sum_apply]
  simp only [hs,action,entry,he,Function.update_self]
  by_cases h : agree i x y
  · have eq : x = y ↔ x i = y i := ⟨fun e => congrFun e i,fun e => by
      funext j
      by_cases hj : j = i
      · rwa [hj]
      · exact h j hj⟩
    have hm := congrArg (fun M : Gate => M (x i) (y i)) ht
    simp only [h,ite_true,Matrix.one_apply]
    simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,eq] using hm
  · have heq : x ≠ y := by rintro rfl; exact h fun _ _ => rfl
    simp [h,heq]

def coeff (K : Gate) (a b : Bit) := (K 0 a + sign b * K 1 (1+a))/2

private theorem inverse (K : Gate) (a u : Bit) :
    ∑ b, coeff K a b * sign (b*u) = K u (u+a) := by
  fin_cases u <;> norm_num [Fin.sum_univ_two,coeff,sign] <;> ring

theorem expansion (i : Site) (K : Gate) :
    site i K * encode =
      ∑ p : Bit × Bit, coeff K p.1 p.2 • pauli (i,p.1,p.2) := by
  ext x l
  have he (a : Bit) : x + Pi.single i a = Function.update x i (x i+a) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [action,← Equiv.sum_comp (Equiv.addLeft (x i))
    (fun b => K (x i) b * encode (Function.update x i b) l),Matrix.sum_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.smul_apply,smul_eq_mul,pauli,of_apply,he,← mul_assoc,← Finset.sum_mul,
    inverse,Equiv.coe_addLeft]

theorem arbitrary_site :
    ∃ R : Decoder Word Bit, IsChannel R ∧ ∀ (i : Site) (K : Gate),
      Restores R (site i K * encode) := by
  obtain ⟨R,hr,h⟩ := (exact_iff pauli).mpr criterion
  refine ⟨R,hr,fun i K => ?_⟩
  rw [expansion]
  exact restores_sum hr (fun p : Bit × Bit => pauli (i,p.1,p.2))
    (fun p => h _) (fun p => coeff K p.1 p.2)

/-- One decoder corrects every trace-preserving one-qubit operation at
every site. Neither the site nor the noise operators are supplied to it. -/
theorem corrects_one_qubit :
    ∃ R : Decoder Word Bit, IsChannel R ∧ ∀ i : Site, ∀ (ι : Type) [Fintype ι]
      (K : ι → Gate), (∑ j, (K j)ᴴ * K j = 1) →
      ∀ ρ : Gate, R (evolve (fun j => site i (K j)) (encode * ρ * encodeᴴ)) = ρ := by
  obtain ⟨R,hr,h⟩ := arbitrary_site
  refine ⟨R,hr,?_⟩
  intro i ι _ K ht ρ
  have he : ∑ j, (site i (K j) * encode)ᴴ * (site i (K j) * encode) = 1 := by
    calc
      _ = encodeᴴ * (∑ j, (site i (K j))ᴴ * site i (K j)) * encode := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [site_complete i K ht,Matrix.mul_one,isometry]
  change R (operation (fun j => site i (K j)) _) = _
  rw [composition]
  exact recovery hr (fun j => h i (K j)) he ρ

end
end Theory.QuantumCode.Five
