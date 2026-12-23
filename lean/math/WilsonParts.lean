import math.WilsonAmplitude

/-!
# Matrices of matrices

The entries of a matrix with indices in Λ × N are grouped to n² parts, which are N × N matrices.
The reflected form is the sum over the parts (`pr_parts`). An operator is woven from the transports
K if it acts on the parts by a matrix with these entries (`Woven`). Bounds of the transports then
give bounds of the parts (`Woven.amp_part`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonRail
open scoped InnerProductSpace Matrix
noncomputable section

section
variable {Λ N : Type} [Fintype Λ] [DecidableEq Λ] [Fintype N] [DecidableEq N]

/-- The part (h,k) of a matrix. -/
def cut (h k : Λ) (X : Matrix (Λ × N) (Λ × N) ℂ) : Matrix N N ℂ := X.submatrix (h,·) (k,·)

/-- The matrix with one nonzero part. -/
def patch (h k : Λ) (A : Matrix N N ℂ) : Matrix (Λ × N) (Λ × N) ℂ :=
  Matrix.of fun a b => if a.1 = h ∧ b.1 = k then A a.2 b.2 else 0

omit [Fintype Λ] [Fintype N] [DecidableEq N] in
theorem cut_patch (h k h' k' : Λ) (A : Matrix N N ℂ) :
    cut h k (patch h' k' A) = if h = h' ∧ k = k' then A else 0 := by
  ext i j
  change (if h = h' ∧ k = k' then A i j else 0) = _
  split_ifs <;> rfl

omit [Fintype Λ] [DecidableEq Λ] [Fintype N] [DecidableEq N] in
theorem cut_ext {X Y : Matrix (Λ × N) (Λ × N) ℂ} (e : ∀ h k, cut h k X = cut h k Y) : X = Y := by
  ext ⟨h,i⟩ ⟨k,j⟩
  exact congrFun (congrFun (e h k) i) j

omit [DecidableEq Λ] [DecidableEq N] in
theorem cut_mul (h k : Λ) (X Y : Matrix (Λ × N) (Λ × N) ℂ) :
    cut h k (X * Y) = ∑ l, cut h l X * cut l k Y := by
  ext i j
  rw [Matrix.sum_apply]
  change (X * Y) (h,i) (k,j) = _
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

omit [Fintype Λ] [DecidableEq Λ] [Fintype N] [DecidableEq N] in
theorem cut_star (h k : Λ) (X : Matrix (Λ × N) (Λ × N) ℂ) : cut h k Xᴴ = (cut k h X)ᴴ := rfl

omit [Fintype Λ] [DecidableEq Λ] [Fintype N] [DecidableEq N] in
theorem cut_sum {ι : Type} (s : Finset ι) (h k : Λ) (X : ι → Matrix (Λ × N) (Λ × N) ℂ) :
    cut h k (∑ i ∈ s, X i) = ∑ i ∈ s, cut h k (X i) := by
  ext i j
  change (∑ i ∈ s, X i) (h,i) (k,j) = _
  rw [Matrix.sum_apply,Matrix.sum_apply]
  rfl

omit [Fintype Λ] [DecidableEq Λ] [Fintype N] [DecidableEq N] in
theorem cut_smul (c : ℝ) (h k : Λ) (X : Matrix (Λ × N) (Λ × N) ℂ) :
    cut h k (c • X) = c • cut h k X := rfl

omit [Fintype Λ] [Fintype N] in
theorem cut_one (h k : Λ) : cut h k (1 : Matrix (Λ × N) (Λ × N) ℂ) = if h = k then 1 else 0 := by
  ext i j
  change (1 : Matrix (Λ × N) (Λ × N) ℂ) (h,i) (k,j) = _
  by_cases e : h = k
  · subst e
    simp [Matrix.one_apply]
  simp [e]

/-- The part (h,k) as a linear map. -/
def part (h k : Λ) : Frob (Λ × N) →ₗ[ℝ] Frob N where
  toFun X := ofMat (cut h k (toMat X))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem part_apply (h k : Λ) (X : Frob (Λ × N)) : part h k X = ofMat (cut h k (toMat X)) := rfl

theorem part_cont (h k : Λ) : Continuous (part (N := N) h k) :=
  LinearMap.continuous_of_finiteDimensional _

theorem inner_parts (X Y : Frob (Λ × N)) : ⟪X,Y⟫_ℝ = ∑ h, ∑ k, ⟪part h k X,part h k Y⟫_ℝ := by
  simp only [inner_entries,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_comm

theorem norm_parts (X : Frob (Λ × N)) : ‖X‖^2 = ∑ h, ∑ k, ‖part h k X‖^2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_parts X X

/-- The parts of A X B*. -/
theorem part_sand (h k : Λ) (A B : Matrix (Λ × N) (Λ × N) ℂ) (X : Frob (Λ × N)) :
    part h k (sand A B X) = ∑ h', ∑ k', sand (cut h h' A) (cut k k' B) (part h' k' X) := by
  rw [part_apply,sand_apply,toMat_ofMat,cut_mul]
  simp only [cut_mul,Finset.sum_mul]
  rw [Finset.sum_comm,map_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [map_sum]
  rfl

end

section
variable [Extra] {G N Λ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype Λ] [DecidableEq Λ] {R : Colour G N}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  [IsProbabilityMeasure P]

/-- The part (h,k) of a function. -/
def piece (h k : Λ) : C(Cell → G,Frob (Λ × N)) →ₗ[ℝ] C(Cell → G,Frob N) where
  toFun ψ := ⟨fun z => part h k (ψ z),(part_cont h k).comp ψ.continuous⟩
  map_add' φ ψ := ContinuousMap.ext fun z => (part h k).map_add (φ z) (ψ z)
  map_smul' c ψ := ContinuousMap.ext fun z => (part h k).map_smul c (ψ z)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem piece_apply (h k : Λ) (ψ : C(Cell → G,Frob (Λ × N))) (z : Cell → G) :
    piece h k ψ z = part h k (ψ z) := rfl

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem piece_half (h k : Λ) {ψ : C(Cell → G,Frob (Λ × N))} (hψ : ψ ∈ Half (Frob (Λ × N))) :
    piece h k ψ ∈ Half (Frob N) := by
  obtain ⟨S,hS,u⟩ := hψ
  exact ⟨S,hS,fun x y e => congrArg (part h k) (u x y e)⟩

omit [Nonempty N] in
omit [T2Space G] in
theorem pr_parts (φ ψ : C(Cell → G,Frob (Λ × N))) : pr P (Frob (Λ × N)) φ ψ =
    ∑ h, ∑ k, pr P (Frob N) (piece h k φ) (piece h k ψ) := by
  have : IsProbabilityMeasure (P.map (axial (G := G))) :=
    Measure.isProbabilityMeasure_map axial_cont.aemeasurable
  have ca := along_cont (G := G) 1
  have i (h k : Λ) : Integrable (fun z => ⟪piece h k φ (reflectAlong 1 z),piece h k ψ z⟫_ℝ)
      (P.map axial) :=
    cont_int (((piece h k φ).continuous.comp ca).inner (piece h k ψ).continuous)
  simp only [pr_apply,inner_parts,← piece_apply]
  rw [integral_finsetSum _ fun h _ => integrable_finsetSum _ fun k _ => i h k]
  exact Finset.sum_congr rfl fun h _ => integral_finsetSum _ fun k _ => i h k

/-- The seminorm of a part. -/
def tile (P : Measure (Cell → G)) [IsProbabilityMeasure P] (ψ : C(Cell → G,Frob (Λ × N)))
    (h k : Λ) : ℝ := amp (pr P (Frob N)) (piece h k ψ)

omit [T2Space G] [Nonempty N] in
theorem tile_nonneg (ψ : C(Cell → G,Frob (Λ × N))) (h k : Λ) : 0 ≤ tile P ψ h k := amp_nonneg _

omit [Nonempty N] in
theorem amp_tiles (l : Limit R ν β P) {ψ : C(Cell → G,Frob (Λ × N))}
    (hψ : ψ ∈ Half (Frob (Λ × N))) :
    amp (pr P (Frob (Λ × N))) ψ ^ 2 = ∑ h, ∑ k, tile P ψ h k ^ 2 := by
  rw [amp_sq (fun x hx => l.pr_pos hx) hψ,pr_parts]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ =>
    (amp_sq (fun x hx => l.pr_pos hx) (piece_half h k hψ)).symm

omit [Nonempty N] in
theorem sum_tiles (l : Limit R ν β P) {ψ : C(Cell → G,Frob (Λ × N))}
    (hψ : ψ ∈ Half (Frob (Λ × N))) :
    ∑ h, ∑ k, tile P ψ h k ≤ Fintype.card Λ * amp (pr P (Frob (Λ × N))) ψ := by
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_
    (mul_nonneg (Nat.cast_nonneg _) (amp_nonneg _)))
  rw [mul_pow,amp_tiles l hψ,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun p : Λ × Λ => tile P ψ p.1 p.2)).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_prod]
  push_cast
  ring

/-- All parts are small. -/
def Low (P : Measure (Cell → G)) [IsProbabilityMeasure P] (ψ : C(Cell → G,Frob (Λ × N))) (x : ℝ) :
    Prop := ∀ h k, Fintype.card Λ * tile P ψ h k ≤ x

omit [Nonempty N] in
theorem Low.amp [Nonempty Λ] (l : Limit R ν β P) {ψ : C(Cell → G,Frob (Λ × N))} {x : ℝ}
    (hψ : ψ ∈ Half (Frob (Λ × N))) (h : Low P ψ x) : amp (pr P (Frob (Λ × N))) ψ ≤ x := by
  have n0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨o⟩ := ‹Nonempty Λ›
  have x0 : 0 ≤ x := (mul_nonneg n0.le (tile_nonneg ψ o o)).trans (h o o)
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ x0)
  rw [amp_tiles l hψ]
  have t (a b : Λ) : tile P ψ a b ^ 2 ≤ (x / Fintype.card Λ)^2 :=
    pow_le_pow_left₀ (tile_nonneg ψ a b) ((le_div_iff₀' n0).mpr (h a b)) 2
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => t a b).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

omit [Nonempty N] in
theorem Low.add (l : Limit R ν β P) {φ ψ : C(Cell → G,Frob (Λ × N))} {x y : ℝ}
    (hφ : φ ∈ Half (Frob (Λ × N))) (hψ : ψ ∈ Half (Frob (Λ × N))) (a : Low P φ x)
    (b : Low P ψ y) : Low P (φ + ψ) (x + y) := fun h k => by
  have s : tile P (φ + ψ) h k ≤ tile P φ h k + tile P ψ h k := by
    rw [tile,map_add]
    exact amp_add l.pr_symm (fun x hx => l.pr_pos hx) (piece_half h k hφ) (piece_half h k hψ)
  have n0 : 0 ≤ (Fintype.card Λ : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left s n0
  linarith only [this,a h k,b h k]

omit [T2Space G] [Nonempty N] in
theorem Low.mono {ψ : C(Cell → G,Frob (Λ × N))} {x y : ℝ} (h : Low P ψ x) (k : x ≤ y) :
    Low P ψ y := fun a b => (h a b).trans k

variable {Ω : Type} [Fintype Ω] {r : ℕ}

/-- The operator T acts on the parts by the transports K. -/
def Woven (r : ℕ) (p : ℝ) (K : Λ → Λ → Ω → Λ → Λ → Ω → C(Cell → G,Frob N →L[ℝ] Frob N))
    (T : C(Cell → G,Frob (Λ × N)) →ₗ[ℝ] C(Cell → G,Frob (Λ × N))) : Prop :=
  ∀ ψ h k, piece h k (T ψ) =
    ∑ h', ∑ k', ∑ ω, ∑ ω', p • trans (K h h' ω k k' ω') r (piece h' k' ψ)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem trans_sub (Λ₁ Λ₂ : C(Cell → G,Frob N →L[ℝ] Frob N)) (ψ : C(Cell → G,Frob N)) :
    trans (Λ₁ - Λ₂) r ψ = trans Λ₁ r ψ - trans Λ₂ r ψ :=
  ContinuousMap.ext fun _ => rfl

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Woven.sub {p : ℝ} {K K' : Λ → Λ → Ω → Λ → Λ → Ω → C(Cell → G,Frob N →L[ℝ] Frob N)}
    {T T' : C(Cell → G,Frob (Λ × N)) →ₗ[ℝ] C(Cell → G,Frob (Λ × N))} (h : Woven r p K T)
    (h' : Woven r p K' T') :
    Woven r p (fun a b ω c d ω' => K a b ω c d ω' - K' a b ω c d ω') (T - T') := by
  intro ψ a b
  rw [LinearMap.sub_apply,map_sub,h,h']
  simp only [trans_sub,smul_sub,Finset.sum_sub_distrib]

omit [Nonempty N] in
/-- Bounds of the transports give bounds of the parts. -/
theorem Woven.amp_part (l : Limit R ν β P) {p : ℝ} (hp : 0 ≤ p)
    {K : Λ → Λ → Ω → Λ → Λ → Ω → C(Cell → G,Frob N →L[ℝ] Frob N)}
    {T : C(Cell → G,Frob (Λ × N)) →ₗ[ℝ] C(Cell → G,Frob (Λ × N))} (w : Woven r p K T)
    {S : Finset Cell} (hS : Slab r S) (u : ∀ a b ω c d ω', Sees S (K a b ω c d ω'))
    {f : Λ → Λ → Ω → Λ → Λ → Ω → ℝ} (f0 : ∀ a b ω c d ω', 0 ≤ f a b ω c d ω')
    (hf : ∀ a b ω c d ω' z, ‖K a b ω c d ω' z‖ ≤ f a b ω c d ω')
    {ψ : C(Cell → G,Frob (Λ × N))} (hψ : ψ ∈ Half (Frob (Λ × N))) (h k : Λ) :
    tile P (T ψ) h k ≤ ∑ h', ∑ k', ∑ ω, ∑ ω', p * f h h' ω k k' ω' * tile P ψ h' k' := by
  have pos : ∀ x ∈ Half (G := G) (Frob N), 0 ≤ pr P (Frob N) x x := fun x hx => l.pr_pos hx
  have m (h' k' : Λ) (ω ω' : Ω) : p • trans (K h h' ω k k' ω') r (piece h' k' ψ) ∈ Half (Frob N) :=
    (Half (Frob N)).smul_mem _ ((slab_ahead hS (u _ _ _ _ _ _)).keep (piece_half h' k' hψ))
  have m1 (h' k' : Λ) (ω : Ω) := (Half (G := G) (Frob N)).sum_mem fun ω' (_ : ω' ∈ Finset.univ) =>
    m h' k' ω ω'
  have m2 (h' k' : Λ) := (Half (G := G) (Frob N)).sum_mem fun ω (_ : ω ∈ Finset.univ) => m1 h' k' ω
  have m3 (h' : Λ) := (Half (G := G) (Frob N)).sum_mem fun k' (_ : k' ∈ Finset.univ) => m2 h' k'
  rw [tile,w]
  refine (amp_sum l.pr_symm pos _ fun h' _ => m3 h').trans (Finset.sum_le_sum fun h' _ => ?_)
  refine (amp_sum l.pr_symm pos _ fun k' _ => m2 h' k').trans (Finset.sum_le_sum fun k' _ => ?_)
  refine (amp_sum l.pr_symm pos _ fun ω _ => m1 h' k' ω).trans (Finset.sum_le_sum fun ω _ => ?_)
  refine (amp_sum l.pr_symm pos _ fun ω' _ => m h' k' ω ω').trans
    (Finset.sum_le_sum fun ω' _ => ?_)
  rw [amp_smul,abs_of_nonneg hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (l.amp_trans hS (u _ _ _ _ _ _) (f0 _ _ _ _ _ _)
    (hf _ _ _ _ _ _) (piece_half h' k' hψ)) hp

end

end
end Theory.WilsonLoom
