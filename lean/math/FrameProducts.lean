import math.FrameStates

/-!
# Product outcomes and joint probabilities

Joint probabilities are assigned to frames on the product index set.
Their restrictions to pairs of local vectors determine the whole list.
Summing over a complete local frame gives the same numbers for every
choice of that frame.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateEffects StateAutomorphisms Universal Composite
open scoped ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "M" => Matrix ι ι ℂ
local notation "N" => Matrix κ κ ℂ
local notation "J" => Matrix (ι × κ) (ι × κ) ℂ

theorem effect_product {E : M} {F : N} (he : Effect E) (hf : Effect F) :
    Effect (E ⊗ₖ F) := by
  refine ⟨he.1.kronecker hf.1,?_⟩
  have eq : 1 - E ⊗ₖ F = (1-E) ⊗ₖ (1 : N) + E ⊗ₖ (1-F) := by
    conv_lhs => lhs; rw [← one_kronecker_one]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [Matrix.sub_apply,Matrix.add_apply,kronecker_apply]
    ring
  rw [eq]
  exact (he.2.kronecker PosSemidef.one).add (he.1.kronecker hf.2)

def pair (v : Outcome ι) (w : Outcome κ) : Outcome (ι × κ) := by
  let u : ι × κ → ℂ := fun a => v.val a.1 * w.val a.2
  have eq : ketbra u u = panel v ⊗ₖ panel w := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [u,panel,ketbra_apply,kronecker_apply,star_mul]
    ring
  exact ⟨u,eq.symm ▸ effect_product v.property w.property⟩

theorem panel_pair (v : Outcome ι) (w : Outcome κ) :
    panel (pair v w) = panel v ⊗ₖ panel w := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [panel,pair,ketbra_apply,kronecker_apply,star_mul]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem density_product {X : M} {Y : N} (hx : X ∈ densities ι) (hy : Y ∈ densities κ) :
    X ⊗ₖ Y ∈ densities (ι × κ) :=
  ⟨hx.1.kronecker hy.1,by rw [trace_kronecker,hx.2,hy.2,one_mul]⟩

/-- Complex span of the density matrices. -/
theorem by_density {P : M → Prop} (z : P 0)
    (add : ∀ X Y, P X → P Y → P (X+Y)) (scale : ∀ (c : ℂ) X, P X → P (c • X))
    (base : ∀ X ∈ densities ι, P X) (X : M) : P X := by
  have real (Y : M) (h : Y.IsHermitian) : P Y := by
    refine on_hermitian z base ?_ ?_ _ h
    · intro a A ha; rw [← Complex.coe_smul]; exact scale _ _ ha
    · intro A B ha hb
      rw [sub_eq_add_neg,← neg_one_smul ℂ B]
      exact add _ _ ha (scale _ _ hb)
  obtain ⟨A,B,ha,hb,rfl⟩ := hermitian_decomposition X
  exact add _ _ (real A ha) (scale _ _ (real B hb))

/-- Product densities span every joint matrix over the complex numbers.
The two factors need not have the same dimension. -/
theorem by_products {P : J → Prop} (z : P 0)
    (add : ∀ X Y, P X → P Y → P (X+Y)) (scale : ∀ (c : ℂ) X, P X → P (c • X))
    (base : ∀ X ∈ densities ι, ∀ Y ∈ densities κ, P (X ⊗ₖ Y)) (Z : J) : P Z := by
  have full (X : M) (Y : N) : P (X ⊗ₖ Y) := by
    refine by_density (P := fun A => P (A ⊗ₖ Y)) ?_ ?_ ?_ ?_ X
    · rwa [zero_kronecker]
    · intro A B ha hb; rw [add_kronecker]; exact add _ _ ha hb
    · intro c A ha; rw [smul_kronecker]; exact scale c _ ha
    · intro A ha
      refine by_density (P := fun B => P (A ⊗ₖ B)) ?_ ?_ ?_ (base A ha) Y
      · rwa [kronecker_zero]
      · intro B C hb hc; rw [kronecker_add]; exact add _ _ hb hc
      · intro c B hb; rw [kronecker_smul]; exact scale c _ hb
  rw [matrix_eq_sum_single Z]
  refine Finset.sum_induction _ P add z (fun i _ => Finset.sum_induction _ P add z ?_)
  rintro ⟨j,l⟩ _
  obtain ⟨i,k⟩ := i
  simpa only [single_kronecker_single,mul_one] using
    full (Matrix.single i j (Z (i,k) (j,l))) (Matrix.single k l 1)

/-- A complex matrix is determined by its traces against pairs of local
rank-one effects. -/
theorem separate_products (D : J)
    (h : ∀ (v : Outcome ι) (w : Outcome κ), (D * panel (pair v w)).trace = 0) :
    D = 0 := by
  have all (Z : J) : (D * Z).trace = 0 := by
    refine by_products (P := fun Z => (D * Z).trace = 0) (by simp) ?_ ?_ ?_ Z
    · intro X Y hx hy; rw [Matrix.mul_add,trace_add,hx,hy,zero_add]
    · intro c X hx; rw [Matrix.mul_smul,trace_smul,hx,smul_zero]
    · intro X hx Y hy
      obtain ⟨v,hv⟩ := resolve (E := X) ⟨hx.1,complement_density hx⟩
      obtain ⟨w,hw⟩ := resolve (E := Y) ⟨hy.1,complement_density hy⟩
      have right (A : M) :
          A ⊗ₖ (∑ j, panel (w j)) = ∑ j, A ⊗ₖ panel (w j) := by
        ext ⟨a,b⟩ ⟨c,d⟩
        simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]
      rw [← hv,← hw,Composite.sum_kronecker]
      simp only [right, Matrix.mul_sum,trace_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [← panel_pair,h]
  exact local_tomography_complex D (fun _ _ _ _ => all _)

theorem table_complex {X : M} (hx : X.IsHermitian) (v : Outcome ι) :
    (table ι X v : ℂ) = (X * panel v).trace := by
  rw [table_apply]
  exact ManyBitPauli.trace_real hx v.property.1.isHermitian

/-- Local tomography as a statement solely about two probability lists. -/
theorem local_tomography {p q : ListSpace (ι × κ)} (hp : Law p) (hq : Law q)
    (h : ∀ v w, p (pair v w) = q (pair v w)) : p = q := by
  obtain ⟨x,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
  obtain ⟨y,⟨hy,rfl⟩,_⟩ := (frame_iff q).mp hq
  apply congrArg (table _)
  apply sub_eq_zero.mp
  apply separate_products
  intro v w
  rw [Matrix.sub_mul,trace_sub,← table_complex hx.1.isHermitian,
    ← table_complex hy.1.isHermitian,h,sub_self]

def independent (p : ListSpace ι) (q : ListSpace κ) : ListSpace (ι × κ) :=
  table _ (decode ι p ⊗ₖ decode κ q)

theorem independent_table {X : M} {Y : N} (hx : X ∈ densities ι) (hy : Y ∈ densities κ) :
    independent (table ι X) (table κ Y) = table _ (X ⊗ₖ Y) := by
  rw [independent,decode_table hx.1.isHermitian,decode_table hy.1.isHermitian]

theorem independent_law {p : ListSpace ι} {q : ListSpace κ} (hp : Law p) (hq : Law q) :
    Law (independent p q) :=
  table_law (density_product (law_coordinates hp).1 (law_coordinates hq).1)

theorem independent_pair {p : ListSpace ι} {q : ListSpace κ} (hp : Law p) (hq : Law q)
    (v : Outcome ι) (w : Outcome κ) : independent p q (pair v w) = p v * q w := by
  obtain ⟨x,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
  obtain ⟨y,⟨hy,rfl⟩,_⟩ := (frame_iff q).mp hq
  rw [independent_table hx hy]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,table_complex (density_product hx hy).1.isHermitian,
    table_complex hx.1.isHermitian,table_complex hy.1.isHermitian,panel_pair,
    product_correlations_factorize]

theorem product_exists_unique {p : ListSpace ι} {q : ListSpace κ} (hp : Law p) (hq : Law q) :
    ∃! r : ListSpace (ι × κ), Law r ∧ ∀ v w, r (pair v w) = p v * q w := by
  refine ⟨_,⟨independent_law hp hq,independent_pair hp hq⟩,?_⟩
  rintro r ⟨hr,he⟩
  exact local_tomography hr (independent_law hp hq) fun v w =>
    (he v w).trans (independent_pair hp hq v w).symm

end
end Theory.FrameTheory
