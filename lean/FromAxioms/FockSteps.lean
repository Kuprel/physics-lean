import FromAxioms.FockAdjoint

/-!
# Normalized ladders between Hilbert sectors

An input to creation has n particles. Its image has n+1 and the sum of
insertions is divided by √(n+1). The reverse contraction has the reciprocal
normalization. The states need not have finite support within a sector.
-/

namespace FromAxioms.FockSteps
noncomputable section
open DiagonalEnergy ExchangeSpace FockLayers FockSlices FockInsertion FockAdjoint
open scoped InnerProductSpace ComplexConjugate

variable {M : Type*} {ε : ℂ} {n : ℕ}

def Law (ε : ℂ) := ε = 1 ∨ ε = -1
theorem Law.unit (h : Law ε) : ‖ε‖ = 1 := by rcases h with rfl | rfl <;> simp
theorem Law.real (h : Law ε) : conj ε = ε := by rcases h with rfl | rfl <;> simp
theorem Law.square (h : Law ε) : ε^2 = 1 := by rcases h with rfl | rfl <;> simp

abbrev L (M : Type*) (ε : ℂ) (n : ℕ) := layer M ε n
abbrev vec (f : L M ε n) : Full M := f.val.val

def root (n : ℕ) := Real.sqrt ((n : ℝ)+1)
theorem positive (n : ℕ) : 0 < root n := by unfold root; positivity
theorem square (n : ℕ) : root n ^ 2 = (n : ℝ)+1 := Real.sq_sqrt (by positivity)

theorem put_add (v : Space M) (x y : Full M) (w : List M) :
    put ε v (x+y) w = put ε v x w + put ε v y w := by
  induction w generalizing x y with
  | nil => simp [put]
  | cons i w ih =>
    have h : slice (x+y) i = slice x i + slice y i := rfl
    rw [put, put, put, h, ih, lp.coeFn_add, Pi.add_apply]
    ring

variable (h : Law ε) (v : Space M)

def raw (f : L M ε n) : L M ε (n+1) :=
  let z := insertAll ε h.unit v (x := vec f) (n := n) f.property
  ⟨⟨z, by
    have e : ⇑z = put ε v (vec f) := funext (insert_eval h.unit v _)
    change Exchange ε z
    rw [e]
    exact exchange_put h.square v f.val.property⟩,
  by
    intro w hw
    change z w = 0
    exact (insert_eval h.unit v _ w).trans (pure_put ε v f.property w hw)⟩

theorem raw_apply (f : L M ε n) (w) : vec (raw h v f) w = put ε v (vec f) w :=
  insert_eval h.unit v (x := vec f) (n := n) f.property w

def sumSlots (n : ℕ) : L M ε n →ₗ[ℂ] L M ε (n+1) where
  toFun := raw h v
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext; apply lp.ext
    funext w
    change vec (raw h v (f+g)) w = vec (raw h v f) w + vec (raw h v g) w
    rw [raw_apply, raw_apply, raw_apply]
    exact put_add v _ _ w
  map_smul' c f := by
    apply Subtype.ext; apply Subtype.ext; apply lp.ext
    funext w
    change vec (raw h v (c • f)) w = c * vec (raw h v f) w
    rw [raw_apply, raw_apply]
    exact put_smul ε c v _ w

def contract (ε : ℂ) (n : ℕ) : L M ε (n+1) →ₗ[ℂ] L M ε n where
  toFun f := ⟨⟨reduce v (vec f), reduce_exchange v _ f.val.property⟩,
    remove v (x := vec f) f.property⟩
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext
    exact map_add (reduce v) (vec f) (vec g)
  map_smul' c f := by
    apply Subtype.ext; apply Subtype.ext
    exact map_smul (reduce v) c (vec f)

def up (n : ℕ) : L M ε n →ₗ[ℂ] L M ε (n+1) :=
  (root n : ℂ)⁻¹ • sumSlots h v n

def down (ε : ℂ) (n : ℕ) : L M ε (n+1) →ₗ[ℂ] L M ε n :=
  (root n : ℂ) • contract v ε n

theorem adjoint (f : L M ε n) (g : L M ε (n+1)) :
    ⟪up h v n f, g⟫_ℂ = ⟪f, down v ε n g⟫_ℂ := by
  change ⟪(root n : ℂ)⁻¹ • vec (sumSlots h v n f), vec g⟫_ℂ =
    ⟪vec f, (root n : ℂ) • vec (contract v ε n g)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
  have he : (root n : ℂ)^2 = n + 1 := by exact_mod_cast square n
  have hn := Complex.ofReal_ne_zero.mpr (positive n).ne'
  have hd : ⟪vec (sumSlots h v n f), vec g⟫_ℂ = ((n : ℂ)+1) * ⟪vec f, vec (contract v ε n g)⟫_ℂ :=
    reverse_dual h.unit h.real v (x := vec f) (y := vec g) (n := n) f.property g.val.property
  rw [hd, ← he]
  field_simp

theorem down_bound (ε : ℂ) (f : L M ε (n+1)) :
    ‖down v ε n f‖ ≤ root n * (‖v‖ * ‖f‖) := by
  change ‖(root n : ℂ) • vec (contract v ε n f)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (positive n)]
  exact mul_le_mul_of_nonneg_left (reduce_le v (vec f)) (positive n).le

theorem up_bound (f : L M ε n) : ‖up h v n f‖ ≤ root n * (‖v‖ * ‖f‖) := by
  have hk := (exists_put h.unit v (x := vec f) (n := n) f.property).choose_spec.2
  change ‖(root n : ℂ)⁻¹ • vec (sumSlots h v n f)‖ ≤ _
  rw [norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (positive n), inv_mul_le_iff₀ (positive n)]
  rw [← mul_assoc, ← sq, square, ← mul_assoc]
  exact hk

theorem norm_up (f : L M ε n) :
    (‖up h v n f‖ : ℂ)^2 = ((‖v‖ : ℂ) * ‖f‖)^2 +
      ε * n * (‖reduce v (vec f)‖ : ℂ)^2 := by
  change (↑‖(root n : ℂ)⁻¹ • vec (sumSlots h v n f)‖ : ℂ)^2 = _
  have hid := norm_identity h.unit h.real v (n := n) (x := vec f) f.property f.val.property h.square
  have he : (root n : ℂ)^2 = n + 1 := by exact_mod_cast square n
  have hn := Complex.ofReal_ne_zero.mpr (positive n).ne'
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (positive n),
    Complex.ofReal_mul, Complex.ofReal_inv, mul_pow, inv_pow]
  rw [← he] at hid
  exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 hn)).mpr hid

theorem fermi : Law (-1) := Or.inr rfl
theorem bose : Law 1 := Or.inl rfl

theorem exclusion_norm (f : L M (-1) n) :
    ‖up fermi v n f‖^2 + (n : ℝ) * ‖reduce v (vec f)‖^2 = (‖v‖ * ‖f‖)^2 := by
  have hid := norm_up fermi v f
  apply Complex.ofReal_injective
  push_cast
  linear_combination hid

theorem fermi_bound (f : L M (-1) n) :
    ‖up fermi v n f‖ ≤ ‖v‖ * ‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← exclusion_norm]
  exact le_add_of_nonneg_right (by positivity)

end
end FromAxioms.FockSteps
