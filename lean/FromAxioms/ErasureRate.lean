import FromAxioms.ErasureLaw

/-!
# Converse for the flagged erasure channel

Use entanglement transmission with a purified encoder, a decoder
isometry chosen after reading the flags and an auxiliary target vector.
The loss is the squared Hilbert-space distance to a maximally entangled
pair times that vector. A vector of norm at most one allows projection
onto the target pair (including zero for a failed flag pattern).
-/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]
open Complex Filter Topology

private theorem norm_contract {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (U : Matrix A B ℂ) (h : Uᴴ * U = 1) (y : A → ℂ) :
    (∑ b, normSq ((Uᴴ *ᵥ y) b)) ≤ ∑ a, normSq (y a) := by
  let x := Uᴴ *ᵥ y
  have he : ∑ a, (y a * star ((U *ᵥ x) a)).re = ∑ b, normSq (x b) := by
    have hg : star (U *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ x := by
      rw [Matrix.star_mulVec,← dotProduct_mulVec]
    have hr := congrArg Complex.re hg
    simp only [dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
      mul_comm ((starRingEnd ℂ) _) _,Complex.mul_conj,Complex.ofReal_re] at hr
    simpa only [Complex.star_def] using hr
  have hg := Finset.sum_nonneg (s := Finset.univ) fun a _ =>
    normSq_nonneg (y a - (U *ᵥ x) a)
  have hp : (∑ a, normSq ((U *ᵥ x) a)) = ∑ b, normSq (x b) := preserves h x
  simp only [Complex.star_def] at he
  simp only [normSq_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    he,hp] at hg
  change (∑ b, normSq (x b)) ≤ _
  linarith

variable {s : N → Bool}

def parts (G Q : Type) (s : N → Bool) :
    (G × (N → Q)) ≃ (G × Wires Q s true) × Wires Q s false :=
  (Equiv.prodCongr (Equiv.refl G) (divide s Q)).trans (Equiv.prodAssoc _ _ _).symm

def slice (X : G × (N → Q) → K → ℂ) (s : N → Bool)
    (a : G × Wires Q s true) (k : K) (b : Wires Q s false) :=
  X ((parts G Q s).symm (a,b)) k

def Read.ideal (r : Read K G Q s) (a : G × Wires Q s true)
    (k : K) [DecidableEq K] (z : K × r.I) := if k = z.1 then r.β a z.2 else 0

variable [DecidableEq K]

def Read.loss (r : Read K G Q s) (X : G × (N → Q) → K → ℂ) :=
  ∑ a, ∑ k, ∑ z, normSq ((r.U *ᵥ slice X s a k) z - r.ideal a k z)


theorem pull_aim (r : Read K G Q s) (a : G × Wires Q s true) (k : K)
    (b : Wires Q s false) :
    (r.Uᴴ *ᵥ r.ideal a k) b = r.aim ((parts G Q s).symm (a,b)) k := by
  have he (x : G × (N → Q)) :
      r.aim x k = target r.U r.β (parts G Q s x).1 (parts G Q s x).2 k := rfl
  rw [he,Equiv.apply_symm_apply]
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Read.ideal,target]

theorem gap_le (r : Read K G Q s) (X : G × (N → Q) → K → ℂ) :
    gap X r.aim ≤ r.loss X := by
  rw [gap,← Equiv.sum_comp (parts G Q s).symm,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := norm_contract r.U r.iso (r.U *ᵥ slice X s a k - r.ideal a k)
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,r.iso,one_mulVec] at h
  simp only [Pi.sub_apply,pull_aim] at h
  exact h

theorem encoded_mass {W : Type} [Fintype W] {X : Matrix W K ℂ} (h : Xᴴ * X = 1) :
    mass X = Fintype.card K := by
  have he (k : K) : (∑ w, normSq (X w k)) = 1 := by
    have hc := congrArg (fun M : Matrix K K ℂ => (M k k).re) h
    simpa [Matrix.mul_apply,Complex.re_sum,mul_comm ((starRingEnd ℂ) _) _,Complex.mul_conj] using hc
  unfold mass
  rw [Finset.sum_comm]
  simp [he]


end
end FromAxioms.Erasure

/-! ## Entanglement transmission rate -/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]
open Filter Topology

structure Code (Q : Type) [Fintype Q] [DecidableEq Q] where
  N : Type
  K : Type
  G : Type
  [positions : Fintype N]
  [messages : Fintype K]
  [extra : Fintype G]
  [compare : DecidableEq N]
  [basis : DecidableEq K]
  [positive : Nonempty K]
  X : Matrix (G × (N → Q)) K ℂ
  iso : Xᴴ * X = 1
  read : ∀ s : N → Bool, Read K G Q s

attribute [instance] Code.positions Code.messages Code.extra Code.compare Code.basis Code.positive

namespace Code

variable (c : Code Q)

def size := Fintype.card c.K
def uses := Fintype.card c.N
def cost (s : c.N → Bool) := (c.read s).loss c.X / (c.size : ℝ)
def error (p : ℝ) := mean p c.cost
def rate := Real.log c.size / ((c.uses : ℝ) * Real.log 2)

theorem cost_nonneg (s : c.N → Bool) : 0 ≤ c.cost s :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Nat.cast_nonneg _)

variable [Nonempty Q]

theorem two (s t : c.N → Bool) :
    Real.log c.size * (1-6*(c.cost s+c.cost t)) ≤
      Real.log 4 + common s t * Real.log (Fintype.card Q) := by
  have hk : 1 ≤ (c.size:ℝ) := by exact_mod_cast (Fintype.card_pos (α := c.K))
  have ht : 1 ≤ (Fintype.card (Part Q s t false false) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Part Q s t false false))
  have he : Real.log (Fintype.card (Part Q s t false false)) =
      (common s t : ℝ) * Real.log (Fintype.card Q) := by
    unfold Part
    rw [Fintype.card_fun,Nat.cast_pow,Real.log_pow]
    rfl
  rw [← he]
  refine logarithmic hk ht (add_nonneg (c.cost_nonneg s) (c.cost_nonneg t)) ?_
  have h := pair (c.read s) (c.read t) c.X
  have hm : mass c.X = (c.size:ℝ) := encoded_mass c.iso
  rw [hm] at h
  have hp : (c.size:ℝ) ≠ 0 := by linarith
  rw [cost,cost,mul_add,mul_div_cancel₀ _ hp,mul_div_cancel₀ _ hp]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (gap_le _ _) (gap_le _ _)) (by norm_num)))

theorem finite_bound {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Real.log c.size * (1-12*c.error p) ≤
      Real.log 4 + c.uses * kept p * Real.log (Fintype.card Q) :=
  average hp _ _ _ c.two

end Code


/-- An asymptotic entanglement-transmission code in qubits per use. -/
def Achieves (Q : Type) [Fintype Q] [DecidableEq Q] (p r : ℝ) :=
  ∃ c : ℕ → Code Q, Tendsto (fun i => (c i).uses) atTop atTop ∧
    Tendsto (fun i => (c i).error p) atTop (𝓝 0) ∧
    Tendsto (fun i => (c i).rate) atTop (𝓝 r)

theorem converse [Nonempty Q] {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (h : Achieves Q p r) :
    r ≤ max 0 (1-2*p) * Real.log (Fintype.card Q) / Real.log 2 := by
  obtain ⟨c,hu,he,hr⟩ := h
  have ht : Tendsto (fun i => ((c i).uses:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ := (hr.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub
    (he.const_mul 12))).mul_const (Real.log 2)
  have h₂ := ((tendsto_const_nhds (x := Real.log 4)).div_atTop ht).add_const
    (kept p * Real.log (Fintype.card Q))
  rw [le_div_iff₀ hl]
  have hb : r*(1-12*0)*Real.log 2 ≤ 0 + kept p * Real.log (Fintype.card Q) := by
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    have hu' : 0 < ((c i).uses:ℝ) := hi
    have hb := (c i).finite_bound hp
    unfold Code.rate
    field_simp
    linarith
  simpa [kept] using hb


end
end FromAxioms.Erasure

/-! ## The zero-rate code and the antidegradable regime -/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]
open Filter Topology

def idleRead (s : N → Bool) (q : Q) : Read Unit Unit Q s where
  I := Wires Q s false
  U := Matrix.of fun i j => if i.2 = j then 1 else 0
  iso := by
    ext a b
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.univ_unique,Finset.sum_singleton,Finset.sum_eq_single a]
    · simp [one_apply]
    · intro x _ hx
      simp [hx]
    · simp
  β := fun a b => if (a.2,b) = divide s Q (fun _ => q) then 1 else 0
  small := by
    rw [Fintype.sum_prod_type,Finset.univ_unique,Finset.sum_singleton,
      ← Fintype.sum_prod_type']
    simp [apply_ite]

def idle (N : Type) [Fintype N] [DecidableEq N] (q : Q) : Code Q where
  N := N
  K := Unit
  G := Unit
  X := Matrix.of fun x _ => if x.2 = fun _ => q then 1 else 0
  iso := by
    ext a b
    simp [Matrix.mul_apply,Fintype.sum_prod_type,apply_ite]
  read := fun s => idleRead s q

theorem idle_cost (s : N → Bool) (q : Q) : (idle N q).cost s = 0 := by
  have he (a : Unit × Wires Q s true) (b : Wires Q s false) :
      ((parts Unit Q s).symm (a,b)).2 = (fun _ => q) ↔ (a.2,b) = divide s Q (fun _ => q) := by
    change (divide s Q).symm (a.2,b) = _ ↔ _
    exact (divide s Q).symm_apply_eq
  unfold Code.cost
  suffices hh : ((idle N q).read s).loss (idle N q).X = 0 by rw [hh,zero_div]
  change (idleRead s q).loss (Matrix.of fun x (_ : Unit) => if x.2 = (fun _ => q) then 1 else 0) = 0
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun z _ => ?_
  apply Complex.normSq_eq_zero.mpr
  apply sub_eq_zero.mpr
  let z' : Unit × Wires Q s false := z
  change (∑ b : Wires Q s false, (if z'.2 = b then (1:ℂ) else 0) *
    (if ((parts Unit Q s).symm (a,b)).2 = (fun _ => q) then 1 else 0)) =
    (if k = z'.1 then (if (a.2,z'.2) = divide s Q (fun _ => q) then 1 else 0) else 0)
  rw [if_pos (Subsingleton.elim k z'.1),Finset.sum_eq_single z'.2]
  · simp only [he,if_true,one_mul]
  · intro b _ hb
    rw [if_neg (Ne.symm hb),zero_mul]
  · simp

theorem zero [Nonempty Q] (p : ℝ) : Achieves Q p 0 := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  refine ⟨fun n => idle (Fin n) q,?_,?_,?_⟩
  · change Tendsto (fun i : ℕ => Fintype.card (Fin i)) atTop atTop
    simp only [Fintype.card_fin]
    exact tendsto_id
  · apply tendsto_const_nhds.congr
    intro i
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [idle_cost (N := Fin i) s q,mul_zero]
  · apply tendsto_const_nhds.congr
    intro i
    unfold Code.rate
    rw [show (idle (Fin i) q).size = 1 from Fintype.card_unique (α := Unit), Nat.cast_one,Real.log_one,zero_div]

theorem zero_capacity [Nonempty Q] {p : ℝ} (h : p ∈ Set.Icc (1/2 : ℝ) 1) :
    IsGreatest {r | Achieves Q p r} 0 := by
  refine ⟨zero p,fun r hr => ?_⟩
  simpa [max_eq_left (by linarith [h.1] : 1-2*p ≤ 0)] using
    converse (p := p) ⟨by linarith [h.1],h.2⟩ hr


end
end FromAxioms.Erasure
