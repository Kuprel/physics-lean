import FromAxioms.TypicalSubspace

/-!
# Bipartite pure-state conversions in Schmidt bases

A matrix is the array of amplitudes. Its squared Hilbert–Schmidt norm
is its probability. The direct protocols use a diagonal measurement at
one end and a common permutation communicated to the other end. The
converse covers all trace-nonincreasing families of product Kraus
operators, including all finite local protocols with classical messages.
Each leaf of a local protocol has a product operator obtained by
multiplying the local operators along its transcript.
-/
namespace FromAxioms.SchmidtConversion
open Matrix Real
open scoped ComplexOrder
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D]
local notation "Op" => Matrix D D ℂ

def mass (X : Op) := ∑ i, ∑ j, ‖X i j‖^2
def ket (p : D → ℝ) : Op := diagonal fun i => (√(p i) : ℂ)
def overlap (p : D → ℝ) (Y : Op) := (ket p * Y).trace

omit [DecidableEq D] in
theorem mass_nonneg (X : Op) : 0 ≤ mass X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq D] in
theorem row_mass (X : Op) (i : D) : (X * Xᴴ) i i = ((∑ j, ‖X i j‖^2 : ℝ) : ℂ) := by
  simp [mul_apply,Complex.mul_conj',Complex.ofReal_sum]

omit [DecidableEq D] in
theorem mass_trace (X : Op) : (X * Xᴴ).trace = (mass X : ℂ) := by
  simp only [trace,diag_apply,row_mass,mass,Complex.ofReal_sum]

theorem mass_ket {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) : mass (ket p) = ∑ i, p i := by
  simp [mass,ket,diagonal_apply,apply_ite,Real.sq_sqrt (hp _)]

/-- Rotate so only rank-many rows can be nonzero. -/
theorem trace_bound (X : Op) : ‖X.trace‖^2 ≤ (X.rank : ℝ) * mass X := by
  let h := (posSemidef_self_mul_conjTranspose X).isHermitian
  let U : Op := h.eigenvectorUnitary
  let Y := Uᴴ * X * U
  let T := {i // h.eigenvalues i ≠ 0}
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have tr : Y.trace = X.trace := by unfold Y; rw [trace_mul_cycle,hu,one_mul]
  have yy : Y * Yᴴ = Uᴴ * (X * Xᴴ) * U := by
    unfold Y
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ U,hu,mul_one,
      conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have mt : mass Y = mass X := by
    apply Complex.ofReal_injective
    rw [← mass_trace,← mass_trace,yy,trace_mul_cycle,hu,one_mul]
  have d : Y * Yᴴ = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [yy]
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at e
    exact e
  have b (i : D) : ‖Y i i‖^2 ≤ ∑ j, ‖Y i j‖^2 :=
    Finset.single_le_sum (f := fun j => ‖Y i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have z (i : D) (e : ¬h.eigenvalues i ≠ 0) : Y i i = 0 := by
    have r := row_mass Y i
    rw [d,diagonal_apply_eq,Function.comp_apply,not_ne_iff.mp e,RCLike.ofReal_zero] at r
    have a : ∑ j, ‖Y i j‖^2 = 0 := by exact_mod_cast r.symm
    have t := (b i).trans_eq a
    simpa using (sq_eq_zero_iff.mp (le_antisymm t (sq_nonneg _)))
  have s : Y.trace = ∑ i : T, Y i i := by
    rw [trace,← Fintype.sum_subtype_add_sum_subtype (fun i => h.eigenvalues i ≠ 0)]
    exact add_eq_left.mpr (Finset.sum_eq_zero fun i _ => z i i.property)
  have bd : ∑ i : T, ‖Y i i‖^2 ≤ mass Y := by
    have e : ∑ i, ‖Y i i‖^2 ≤ mass Y := Finset.sum_le_sum fun i _ => b i
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => h.eigenvalues i ≠ 0)] at e
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans e
  have rk : X.rank = Fintype.card T := by
    rw [← rank_self_mul_conjTranspose X]; exact h.rank_eq_card_non_zero_eigs
  rw [← tr,← mt,rk,s]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left bd (by positivity)))
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : T => (1:ℝ)) (fun i => ‖Y i i‖)

/-- The overlap with a broad Schmidt distribution is small at low rank. -/
theorem flat {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) {b : ℝ} (h : ∀ i, p i ≤ b)
    (Y : Op) {r : ℕ} (hr : Y.rank ≤ r) :
    ‖overlap p Y‖^2 ≤ ((r : ℝ)*b) * mass Y := by
  have m : mass (ket p * Y) ≤ b * mass Y := by
    simp only [mass,ket,diagonal_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (hp _),Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  rw [mul_assoc]
  refine (trace_bound _).trans (mul_le_mul ?_ m (mass_nonneg _) (by positivity))
  exact_mod_cast (rank_mul_le_right (ket p) Y).trans hr

theorem small {p : D → ℝ} (hp : ∀ i, 0 ≤ p i) (Y : Op) :
    ‖overlap p Y‖^2 ≤ (∑ i, p i) * mass Y := by
  simp only [overlap,trace,diag_apply,ket,diagonal_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(p i)) (fun i => ‖Y i i‖)
  simp only [Real.sq_sqrt (hp _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => ‖Y i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    (Finset.sum_nonneg fun _ _ => hp _))

/-- The total overlap with the target includes all retained transcripts.
Failure outcomes can be added without lowering fidelity. -/
def Possible (p q : D → ℝ) (f : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A B : J → Op),
    (∀ X, ∑ j, mass (A j * X * (B j)ᴴ) ≤ mass X) ∧
      f ≤ ∑ j, ‖overlap q (A j * ket p * (B j)ᴴ)‖^2

private theorem triangle (a b : ℂ) : ‖a+b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
  have r := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  linarith only [r,sq_nonneg (‖a‖-‖b‖)]

/-- Approximate the input by a low-rank matrix. -/
theorem input_bound {p q : D → ℝ} {f b : ℝ} (h : Possible p q f)
    (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1) (hb : 0 ≤ b) (hq' : ∀ i, q i ≤ b)
    {X Y : Op} (parts : ket p = X + Y) (hx : mass X ≤ 1) {r : ℕ} (rk : X.rank ≤ r) :
    f ≤ 2 * (r*b + mass Y) := by
  obtain ⟨J,_,A,B,norm,ok⟩ := h
  have step (j : J) : ‖overlap q (A j * ket p * (B j)ᴴ)‖^2 ≤
      2 * ((r*b) * mass (A j * X * (B j)ᴴ) + mass (A j * Y * (B j)ᴴ)) := by
    have rank' := (rank_mul_le_left (A j * X) (B j)ᴴ).trans
      ((rank_mul_le_right (A j) X).trans rk)
    have e := small hq (A j * Y * (B j)ᴴ)
    rw [sq,one_mul] at e
    rw [parts,Matrix.mul_add,Matrix.add_mul,overlap,Matrix.mul_add,trace_add]
    exact (triangle _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (flat hq hq' _ rank') e) (by norm_num))
  refine ok.trans ((Finset.sum_le_sum fun j _ => step j).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_right (by positivity) ((norm X).trans hx)) (norm Y)) (by norm_num)

/-- Approximate the target by a vector with small Schmidt weights. -/
theorem output_bound {p q : D → ℝ} {f b : ℝ} (h : Possible p q f)
    (hp : mass (ket p) ≤ 1) {r : ℕ} (rk : (ket p).rank ≤ r)
    {s t : D → ℝ} (parts : ket q = ket s + ket t) (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i, 0 ≤ t i) (hb : 0 ≤ b) (hs' : ∀ i, s i ≤ b) :
    f ≤ 2 * (r*b + ∑ i, t i) := by
  obtain ⟨J,_,A,B,norm,ok⟩ := h
  have step (j : J) : ‖overlap q (A j * ket p * (B j)ᴴ)‖^2 ≤
      (2 * (r*b + ∑ i, t i)) * mass (A j * ket p * (B j)ᴴ) := by
    have rank' := (rank_mul_le_left (A j * ket p) (B j)ᴴ).trans
      ((rank_mul_le_right (A j) _).trans rk)
    rw [overlap,parts,Matrix.add_mul,trace_add,mul_assoc (2:ℝ),add_mul]
    exact (triangle _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (flat hs hs' _ rank') (small ht _)) (by norm_num))
  refine ok.trans ((Finset.sum_le_sum fun j _ => step j).trans ?_)
  rw [← Finset.mul_sum]
  have : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun _ _ => ht _
  exact mul_le_of_le_one_right (by positivity) ((norm _).trans hp)

/-- A diagonal local measurement has effects a σ i, with the remaining
probability assigned to a failure outcome. Both sides apply σ in branch σ. -/
def Direct (p q : D → ℝ) (f : ℝ) : Prop :=
  ∃ a : Equiv.Perm D → D → ℝ, (∀ σ i, 0 ≤ a σ i) ∧ (∀ i, ∑ σ, a σ i ≤ 1) ∧
    f ≤ ∑ σ, (∑ i, √(q (σ i)) * (√(a σ i) * √(p i)))^2

theorem Direct.possible {p q : D → ℝ} {f : ℝ} (h : Direct p q f) : Possible p q f := by
  obtain ⟨a,ha,hs,hf⟩ := h
  let U := fun σ : Equiv.Perm D => (1 : Op).submatrix σ.symm (Equiv.refl D)
  have out (σ : Equiv.Perm D) (X : Op) (i j : D) :
      (U σ * ket (a σ) * X * (U σ)ᴴ) (σ i) (σ j) = (√(a σ i) : ℂ) * X i j := by
    unfold U ket
    rw [Matrix.mul_assoc _ (diagonal _),one_submatrix_mul,conjTranspose_submatrix,
      conjTranspose_one,mul_submatrix_one]
    simp
  refine ⟨Equiv.Perm D,inferInstance,fun σ => U σ * ket (a σ),U,?_,?_⟩
  · intro X
    have eq (σ : Equiv.Perm D) :
        mass (U σ * ket (a σ) * X * (U σ)ᴴ) = ∑ i, a σ i * ∑ j, ‖X i j‖^2 := by
      rw [mass,← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp σ,Finset.mul_sum]
      simp only [out,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (ha _ _)]
    simp only [eq]
    rw [mass,Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hs i)
  refine hf.trans_eq (Finset.sum_congr rfl fun σ _ => ?_)
  conv_rhs => rw [overlap,trace,← Equiv.sum_comp σ]
  have inner (i : D) : (ket q * (U σ * ket (a σ) * ket p * (U σ)ᴴ)) (σ i) (σ i) =
      (√(q (σ i)) : ℂ) * (↑√(a σ i) * ↑√(p i)) := by
    change (diagonal (fun i => (√(q i) : ℂ)) * (U σ * ket (a σ) * ket p * (U σ)ᴴ)) (σ i) (σ i) = _
    rw [diagonal_mul,out]
    simp [ket]
  simp only [diag_apply,inner]
  rw [show (∑ i, (√(q (σ i)) : ℂ) * (↑√(a σ i) * ↑√(p i))) =
    ((∑ i, √(q (σ i)) * (√(a σ i) * √(p i)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- A doubly stochastic action on the desired (possibly subnormalized)
weights gives an explicit one-way protocol via a random permutation.
The filter probabilities are defined even for zero input weights. -/
theorem from_mixture {p q t : D → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ t i)
    {M : Matrix D D ℝ} (hm : M ∈ doublyStochastic ℝ D) (le : ∀ i, (M *ᵥ t) i ≤ p i) :
    Direct p q ((∑ i, √(q i) * √(t i))^2) := by
  obtain ⟨w,hw,sw,rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  let a := fun (σ : Equiv.Perm D) (i : D) => w σ * t (σ i)
  have ha (σ i) : 0 ≤ a σ i := mul_nonneg (hw _) (ht _)
  have sum (i : D) : ∑ σ, a σ i ≤ p i := by
    simpa only [sum_mulVec,smul_mulVec,permMatrix_mulVec,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Function.comp_apply,a] using le i
  refine ⟨fun σ i => a σ i / p i,fun σ i => div_nonneg (ha _ _) (hp _),?_,?_⟩
  · intro i
    rw [← Finset.sum_div]
    rcases (hp i).eq_or_lt with e|h
    · simp [← e]
    exact (div_le_one h).mpr (sum i)
  have eq (σ : Equiv.Perm D) (i : D) : √(a σ i / p i) * √(p i) =
      √(w σ) * √(t (σ i)) := by
    rw [← sqrt_mul (div_nonneg (ha _ _) (hp _)),← sqrt_mul (hw _)]
    rcases (hp i).eq_or_lt with e|h
    · have z : a σ i = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun τ => a τ i) (fun _ _ => ha _ _) (Finset.mem_univ σ)).trans
          ((sum i).trans_eq e.symm)) (ha _ _)
      change √(a σ i / p i * p i) = √(a σ i)
      simp [z]
    rw [div_mul_cancel₀ _ h.ne']
  have e (σ : Equiv.Perm D) :
      (∑ i, √(q (σ i)) * (√(a σ i / p i) * √(p i)))^2 =
        w σ * (∑ i, √(q i) * √(t i))^2 := by
    simp only [eq]
    conv_rhs => rw [← Equiv.sum_comp σ (fun i => √(q i) * √(t i)),← sq_sqrt (hw σ),← mul_pow,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e,← Finset.sum_mul,sw,one_mul,le_refl]

end
end FromAxioms.SchmidtConversion
