import math.WilsonSlices

/-!
# Transports X ↦ U(z) X V(z)*

`Frob I` is the Euclidean space of the complex I × I matrices. The transport with
Λ(z) X = U(θ₀z) X V(z)*, where U and V are functions of the later slices and θ₀ is the reflection
of the time, has products of the same form. Its diagonal coefficients at the matrix units split
into a factor from U and a factor from V, and these are bounded by the pairings of the products
of U and of V with their mirror images (`Limit.split_sand`). With `Limit.ruled` this gives the
growth of all matrix functions (`Limit.slow_matrix`).
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open scoped InnerProductSpace Matrix
noncomputable section

/-! ## The Euclidean space of matrices -/

/-- Complex matrices with the inner product Re tr(A* B). -/
def Frob (I : Type) : Type := Matrix I I ℂ

section
variable {I : Type} [Fintype I]

instance : NormedAddCommGroup (Frob I) := Matrix.frobeniusNormedAddCommGroup

variable [DecidableEq I]

instance : InnerProductSpace ℝ (Frob I) := matrixInner

instance : FiniteDimensional ℝ (Frob I) := inferInstanceAs (FiniteDimensional ℝ (Matrix I I ℂ))

theorem frob_inner (A B : Frob I) :
    ⟪A,B⟫_ℝ = (Matrix.trace ((show Matrix I I ℂ from A)ᴴ * (show Matrix I I ℂ from B))).re := rfl

/-- The entries as a linear map to the matrices with the topology of the entries. -/
def toMat : Frob I →ₗ[ℝ] Matrix I I ℂ := LinearMap.id

/-- A matrix as a vector of the Euclidean space. -/
def ofMat : Matrix I I ℂ →ₗ[ℝ] Frob I := LinearMap.id

theorem toMat_ofMat (A : Matrix I I ℂ) : toMat (ofMat A) = A := rfl

theorem ofMat_toMat (A : Frob I) : ofMat (toMat A) = A := rfl

theorem toMat_cont : Continuous (toMat (I := I)) := LinearMap.continuous_of_finiteDimensional _

theorem ofMat_cont : Continuous (ofMat (I := I)) := LinearMap.continuous_of_finiteDimensional _

theorem inner_mat (A B : Frob I) : ⟪A,B⟫_ℝ = ((toMat A)ᴴ * toMat B).trace.re := rfl

theorem inner_entries (A B : Frob I) : ⟪A,B⟫_ℝ = ∑ i, ∑ j, ⟪toMat A i j,toMat B i j⟫_ℝ := by
  rw [inner_mat,Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.inner]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl

/-- The map X ↦ A X B*. -/
def sand (A B : Matrix I I ℂ) : Frob I →L[ℝ] Frob I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ofMat (A * toMat X * Bᴴ)
      map_add' := fun X Y => by rw [map_add,Matrix.mul_add,Matrix.add_mul,map_add]
      map_smul' := fun c X => by
        rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul]
        rfl }

theorem sand_apply (A B : Matrix I I ℂ) (X : Frob I) : sand A B X = ofMat (A * toMat X * Bᴴ) := rfl

theorem sand_mul (A B A' B' : Matrix I I ℂ) :
    (sand A B).comp (sand A' B') = sand (A * A') (B * B') := by
  ext1 X
  rw [ContinuousLinearMap.comp_apply,sand_apply,sand_apply,sand_apply,toMat_ofMat,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem sand_one : sand (1 : Matrix I I ℂ) 1 = ContinuousLinearMap.id ℝ (Frob I) := by
  ext1 X
  rw [sand_apply,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  rfl

theorem sand_adjoint (A B : Matrix I I ℂ) (X Y : Frob I) :
    ⟪sand A B X,Y⟫_ℝ = ⟪X,sand Aᴴ Bᴴ Y⟫_ℝ := by
  rw [sand_apply,sand_apply,inner_mat,inner_mat,toMat_ofMat,toMat_ofMat,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem sand_cont {X : Type} [TopologicalSpace X] {A B : X → Matrix I I ℂ} (hA : Continuous A)
    (hB : Continuous B) : Continuous fun x => sand (A x) (B x) := by
  refine continuous_clm_apply.mpr fun Y => ?_
  exact ofMat_cont.comp ((hA.mul continuous_const).mul hB.matrix_conjTranspose)

/-- The coefficient at a matrix unit. -/
theorem sand_unit (A B : Matrix I I ℂ) (i j : I) (c : ℂ) :
    ⟪ofMat (Matrix.single i j c),sand A B (ofMat (Matrix.single i j c))⟫_ℝ =
      Complex.normSq c * ⟪A i i,B j j⟫_ℝ := by
  have e : ((Matrix.single i j c)ᴴ * (A * Matrix.single i j c * Bᴴ)).trace =
      (Complex.normSq c : ℂ) * (A i i * star (B j j)) := by
    have k : (A * Matrix.single i j c * Bᴴ) i j = A i i * c * star (B j j) := by
      simp [Matrix.mul_apply,Matrix.single_apply,ite_and]
    rw [Matrix.conjTranspose_single,Matrix.trace_single_mul,k,Complex.normSq_eq_conj_mul_self]
    simp only [smul_eq_mul,Complex.star_def]
    ring
  rw [inner_mat,sand_apply,toMat_ofMat,toMat_ofMat,e,Complex.re_ofReal_mul]
  congr 1
  simp [Complex.inner]
  ring

end

/-! ## Products of translates -/

section
variable [Extra] {G I : Type} [Fintype I] [DecidableEq I]

/-- The product of n translates of a matrix function. -/
def stack (U : (Cell → G) → Matrix I I ℂ) (r : ℕ) : ℕ → (Cell → G) → Matrix I I ℂ
  | 0, _ => 1
  | n+1, z => U z * stack U r n (shift (ahead r) z)

theorem stack_cont [TopologicalSpace G] {U : (Cell → G) → Matrix I I ℂ} (h : Continuous U)
    (r n : ℕ) : Continuous (stack U r n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact h.mul (ih.comp (shift_cont _))

theorem stack_late {U : (Cell → G) → Matrix I I ℂ} (h : Late U) (r n : ℕ) :
    Late (stack U r n) := by
  induction n with
  | zero => exact ⟨∅,by simp,fun _ _ _ => rfl⟩
  | succ n ih => exact (h.pair (ih.shift (ahead_time r))).map fun p => p.1 * p.2

theorem stack_fold (U : (Cell → G) → Matrix I I ℂ) (r n : ℕ) (z : Cell → G) :
    stack (fun z => U (fold z)) r n z = stack U r n (fold z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change U (fold z) * stack (fun z => U (fold z)) r n (shift (ahead r) z) = _
    rw [ih,fold_shift (ahead_time r)]
    rfl

theorem climb_sand (U V : (Cell → G) → Matrix I I ℂ) (r n : ℕ) (z : Cell → G) :
    climb (fun z => sand (U z) (V z)) r n z = sand (stack U r n z) (stack V r n z) := by
  induction n generalizing z with
  | zero => exact sand_one.symm
  | succ n ih =>
    change (sand (U z) (V z)).comp (climb _ r n _) = _
    rw [ih,sand_mul]
    rfl

end

/-! ## The growth of matrix functions -/

section
variable [Extra] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] {R : Colour G N}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {r : ℕ} {c : ℝ}

/-- The pairing of a function of the later slices with its mirror image is not negative. -/
theorem _root_.Theory.WilsonVacuum.Limit.late_pos (h : Limit R ν β P) (hb : 0 ≤ β) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : (Cell → G) → F}
    (cf : Continuous f) (lf : Late f) : 0 ≤ ∫ z, ⟪f (fold z),f z⟫_ℝ ∂P.map axial := by
  obtain ⟨T,hT,u⟩ := lf
  have k := h.fold_weighted hb (E := ∅) (by simp) hT (squares_inner cf) (inner_reads u)
  have e : ∀ z : Cell → G, agree R ∅ z (fold z) = 1 := fun z => by simp [agree]
  simp only [e,mul_one] at k
  rw [integral_mul_const] at k
  refine (nonneg_of_mul_nonneg_left k (Real.exp_pos _)).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun z => real_inner_comm _ _)

/-- One entry is bounded by the whole matrix. -/
theorem _root_.Theory.WilsonVacuum.Limit.entry_le [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 ≤ β) {f : (Cell → G) → Matrix I I ℂ} (cf : Continuous f) (lf : Late f) (i j : I) :
    ∫ z, ⟪f (fold z) i j,f z i j⟫_ℝ ∂P.map axial ≤
      ∫ z, ⟪ofMat (f (fold z)),ofMat (f z)⟫_ℝ ∂P.map axial := by
  have cv := fold_cont (G := G)
  have ce (i j : I) : Continuous fun z => f z i j :=
    (continuous_apply j).comp ((continuous_apply i).comp cf)
  have p (i j : I) : 0 ≤ ∫ z, ⟪f (fold z) i j,f z i j⟫_ℝ ∂P.map axial :=
    h.late_pos hb (ce i j) (lf.map fun A => A i j)
  have it (i j : I) : Integrable (fun z => ⟪f (fold z) i j,f z i j⟫_ℝ) (P.map axial) :=
    whole_int _ (((ce i j).comp cv).inner (ce i j))
  simp only [inner_entries,toMat_ofMat]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => it i j]
  simp only [integral_finsetSum _ fun j _ => it _ j]
  exact (Finset.single_le_sum (f := fun j => ∫ z, ⟪f (fold z) i j,f z i j⟫_ℝ ∂P.map axial)
    (fun j _ => p i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∫ z, ⟪f (fold z) i j,f z i j⟫_ℝ ∂P.map axial)
        (fun i _ => Finset.sum_nonneg fun j _ => p i j) (Finset.mem_univ i))

/-- **The coefficients of a transport at the matrix units.** -/
theorem _root_.Theory.WilsonVacuum.Limit.split_sand [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 ≤ β) {U V : (Cell → G) → Matrix I I ℂ} (cU : Continuous U) (lU : Late U)
    (cV : Continuous V) (lV : Late V) {K₁ K₂ c₁ c₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : ∀ᶠ n in atTop, ∫ z, ⟪ofMat (stack U r (2*n) (fold z)),ofMat (stack U r (2*n) z)⟫_ℝ
      ∂P.map axial ≤ K₁ * c₁^(2*n))
    (h₂ : ∀ᶠ n in atTop, ∫ z, ⟪ofMat (stack V r (2*n) (fold z)),ofMat (stack V r (2*n) z)⟫_ℝ
      ∂P.map axial ≤ K₂ * c₂^(2*n)) (hc : c₁ * c₂ = c^2) (i j : I) (x : ℂ) :
    Split P (fun z => sand (U (fold z)) (V z)) r c (ofMat (Matrix.single i j x)) := by
  refine ⟨Complex.normSq x * √(K₁*K₂),mul_nonneg (Complex.normSq_nonneg _) (Real.sqrt_nonneg _),?_⟩
  filter_upwards [h₁,h₂] with n h₁ h₂
  have cu := stack_cont cU r (2*n)
  have cv := stack_cont cV r (2*n)
  have lu := stack_late lU r (2*n)
  have lv := stack_late lV r (2*n)
  have entry {f : (Cell → G) → Matrix I I ℂ} (cf : Continuous f) (i j : I) :
      Continuous fun z => f z i j := (continuous_apply j).comp ((continuous_apply i).comp cf)
  have cs : Continuous fun z => Complex.normSq x • stack U r (2*n) z i i :=
    (entry cu i i).const_smul (Complex.normSq x)
  refine ⟨⟨fun z => Complex.normSq x • stack U r (2*n) z i i,cs⟩,
    ⟨fun z => stack V r (2*n) z j j,entry cv j j⟩,lu.map fun A => Complex.normSq x • A i i,
    lv.map fun A => A j j,fun z => ?_,?_⟩
  · have e := climb_sand (fun z => U (fold z)) V r (2*n) z
    rw [stack_fold] at e
    rw [e,sand_unit]
    exact (real_inner_smul_left _ _ _).symm
  have a := (h.entry_le hb cu lu i i).trans h₁
  have b := (h.entry_le hb cv lv j j).trans h₂
  have a0 := h.late_pos hb (entry cu i i) (lu.map fun A => A i i)
  have b0 := h.late_pos hb (entry cv j j) (lv.map fun A => A j j)
  change (∫ z, ⟪Complex.normSq x • stack U r (2*n) (fold z) i i,
    Complex.normSq x • stack U r (2*n) z i i⟫_ℝ ∂P.map axial) *
      (∫ z, ⟪stack V r (2*n) (fold z) j j,stack V r (2*n) z j j⟫_ℝ ∂P.map axial) ≤ _
  simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  rw [integral_const_mul]
  have m := mul_le_mul a b b0 (a0.trans a)
  have p := mul_le_mul_of_nonneg_left m (mul_self_nonneg (Complex.normSq x))
  rw [← mul_assoc] at p
  refine p.trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hK₁ hK₂),← pow_mul,mul_comm (2*n) 2,pow_mul c 2,
    ← hc,mul_pow]
  ring

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A matrix function is a sum of real functions times matrix units. -/
theorem matrix_sum (ψ : C(Cell → G,Frob I)) :
    ψ = ∑ i, ∑ j, (times (ofMat (Matrix.single i j (1:ℂ)))
        ⟨fun z => (toMat (ψ z) i j).re,Complex.continuous_re.comp ((continuous_apply j).comp
          ((continuous_apply i).comp (toMat_cont.comp ψ.continuous)))⟩ +
      times (ofMat (Matrix.single i j Complex.I))
        ⟨fun z => (toMat (ψ z) i j).im,Complex.continuous_im.comp ((continuous_apply j).comp
          ((continuous_apply i).comp (toMat_cont.comp ψ.continuous)))⟩) := by
  ext z
  simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.add_apply,times_apply,
    ContinuousMap.coe_mk]
  apply (LinearEquiv.refl ℝ (Matrix I I ℂ)).injective
  change toMat (ψ z) = toMat _
  simp only [map_sum,map_add,map_smul,toMat_ofMat]
  conv_lhs => rw [Matrix.matrix_eq_sum_single (toMat (ψ z))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_single,Matrix.smul_single,← Matrix.single_add]
  congr 1
  simp [Complex.re_add_im]

omit [Nonempty N] in
theorem _root_.Theory.WilsonVacuum.Limit.slow_matrix [IsProbabilityMeasure P] (h : Limit R ν β P)
    {Λ : C(Cell → G,Frob I →L[ℝ] Frob I)} (a : Ahead Λ) (f : Faces r Λ Λ) {S : Finset Cell}
    (s : ∀ i j x, Ruled R P Λ r c (ofMat (Matrix.single i j x)) S) {ψ : C(Cell → G,Frob I)}
    (t : Thru R S ψ) : Slow (pr P (Frob I)) (Half (Frob I)) (trans Λ r) c ψ := by
  have F := h.frame a f
  rw [matrix_sum ψ]
  refine Slow.sum F _ fun i _ => Slow.sum F _ fun j _ => Slow.add F (s i j 1 _ ?_)
    (s i j Complex.I _ ?_)
  · exact ⟨ContinuousMap.continuous _,fun x y k => by
      change (toMat (ψ x) i j).re = (toMat (ψ y) i j).re
      rw [t.fiber x y k]⟩
  exact ⟨ContinuousMap.continuous _,fun x y k => by
    change (toMat (ψ x) i j).im = (toMat (ψ y) i j).im
    rw [t.fiber x y k]⟩

end

end
end Theory.WilsonRail
