import math.SourceReconstruction
import math.PoleCalibration
import math.DiagonalOutcomes

/-!
# Register calibration from the actual one-bit readout

The recorded effects are built by appending one bit at a time. No
agreement with matrix entries is postulated. The first measurement
selects the pole, which is fixed by both port conventions. The tensor
product rule then identifies all diagonal readings, even on correlated
preparations. Grouping the recorded outcomes suffices.
-/
namespace Theory
noncomputable section
open StateCount Laboratory Reconstruction QuantumTheory ManyTables ManyBitPauli
open CompleteReadouts
open scoped TensorProduct

namespace FiniteRecords
open Set Matrix PairTables ThreeDimensions TwoBits BitCoords QuantumReadings QuantumCone
open QubitFromModel PairFromModel Products
open scoped Matrix.Norms.Elementwise

variable {F : ℕ → System}

theorem pole_fixed (J : PairWigner.Chart) (k : ℕ) (v : Coord 2 → ℝ) :
    SiteAxes.axis J k v (Sum.inl ()) = v (Sum.inl ()) := by
  unfold SiteAxes.axis
  split
  · rfl
  · change (aboutPole (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) (Sum.inl ()) = _
    simp [Matrix.mulVec,dotProduct,aboutPole,Fintype.sum_sum_type]

/-- Equality on simple tensors is enough to identify the linear
reading on the entire span of joint preparations. -/
theorem split_read (T : Tables F) (b : Sites F) (n : ℕ) (i : Bits (n+2))
    (e : Module.Dual ℝ (F (size n)).Space) (f : Module.Dual ℝ (F 2).Space)
    (left : ∀ x, e x = (matrix T b n x (Fin.init i) (Fin.init i)).re)
    (right : ∀ y, f y = ((b (n+1) y).val (i (Fin.last _)) (i (Fin.last _))).re)
    (z : (F (size (n+1))).Space) :
    f (slice ((lastTable T n).table z) e) = (matrix T b (n+1) z i i).re := by
  let A := lastTable T n
  let U := LinearEquiv.ofBijective A.table ⟨System.injective _ A.separates,A.onto⟩
  let r := RegisterReadout.output (matrix T b (n+1)) i
  have eq : TensorProduct.dualDistrib ℝ _ _ (e ⊗ₜ[ℝ] f) = r ∘ₗ U.symm.toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have fact : A.table (U.symm (x ⊗ₜ[ℝ] y)) = x ⊗ₜ[ℝ] y := U.apply_symm_apply _
    change e x * f y = (matrix T b (n+1) (U.symm (x ⊗ₜ[ℝ] y)) i i).re
    have im : (matrix T b n x (Fin.init i) (Fin.init i)).im = 0 := by
      have h := congrArg Complex.im ((matrix_hermitian T b x).apply (Fin.init i) (Fin.init i))
      simp at h
      linarith
    rw [split_entry T b fact,left,right,Complex.mul_re,im,zero_mul,sub_zero]
  rw [← ProductLimits.read,eq]
  change r (U.symm (U z)) = r z
  exact congrArg r (U.symm_apply_apply z)

section Pole
variable {T : Tomography F} {L : Labs T} (D : Dynamics L)
    (X : Complete (observed D 2) 2)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S) (cal : UnitOnBase (L.tests 2).weight C)
    (M : PairFaceIsBit C (Laboratory.pair L)) (measured : homog C M.test = X.p 0)
    (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (ball : K '' S = unitBall 2)
    (pole_eq : K M.poleState = pole 2)
    (hi : (interior S).Nonempty) (J : PairWigner.Chart)

local notation "B" => SiteAxes.sites C hi K J

include cal measured ball pole_eq in
/-- The two pole readings are the two diagonal entries in either port. -/
theorem local_read (k : ℕ) (i : Fin 2) (x : (F 2).Space) :
    X.p i x = ((B k x).val i i).re := by
  let e := Complex.reCLM.toLinearMap.comp ((Matrix.entryLinearMap ℝ ℂ i i).comp
    ((Submodule.subtype _).comp (B k).toLinearMap))
  suffices X.p i = e from LinearMap.congr_fun this x
  apply LinearMap.ext_on (WeightedReachability.base_spans (L.tests 2).weight)
  intro z hz
  let v := (C.coords z).2
  have eq : C.coords z = (1,v) := CalibratedPair.unit D C cal hz
  have axes : blochChart.coords (B k z) = (1,labels.symm (SiteAxes.axis J k (K v))) := by
    let h : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).Nonempty :=
      ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩
    let b := bitEquiv blochChart h
    let a := (LinearEquiv.refl ℝ ℝ).prodCongr ((SiteAxes.axis J k).trans labels.symm)
    change b (b.symm (a (SiteAxes.lift K (C.coords z)))) = _
    rw [b.apply_symm_apply,eq]
    have lifted : SiteAxes.lift K (1,v) = (1,K v) := by
      change ((1 : ℝ),K.linear v + (1 : ℝ) • K 0) = _
      rw [one_smul]
      exact congrArg (fun w => ((1 : ℝ),w)) (congrFun K.toAffineMap.decomp v).symm
    rw [lifted]
    rfl
  let A := (B k z).val
  have total : (A 0 0).re + (A 1 1).re = 1 := congrArg Prod.fst axes
  have diff : (A 0 0).re - (A 1 1).re = K v (Sum.inl ()) := by
    have h := congrArg (fun t => labels t.2 (Sum.inl ())) axes
    simp only [LinearEquiv.apply_symm_apply,pole_fixed] at h
    exact h
  change X.p i z = (A i i).re
  rw [← PairOmissions.axes D X C cal M measured K
    ball pole_eq i,homog_unit C _ eq,ruleOf_apply]
  fin_cases i <;>
    simp [PairOmissions.axis,TwoBits.eval,yes,smul_dotProduct,neg_dotProduct,pole_dotProduct] <;>
    linarith

end Pole

variable {T : Tomography F} {L : Labs T} (D : Dynamics L)
  (X : Complete (observed D 2) 2) (b : Sites F)
  (read : ∀ k i x, X.p i x = ((b k x).val i i).re)
  (unit : ∀ n, LaboratoryPairs.Units L (show 1 ≤ size n from Nat.one_le_pow _ _ (by decide))
    (show 1 ≤ 2 by decide))
local notation "T₀" => Laboratory.tables L
local notation "O₀" => observed D

/-- The precise linear functional forced by an outcome string. -/
def diagonal (L : Labs T) (b : Sites F) (n : ℕ) (i : Fin (size n)) :=
  RegisterReadout.output (matrix (Laboratory.tables L) b n) ((number n).symm i)

include read in
theorem first (i : Fin 2) (x : (F 2).Space) : diagonal L b 0 i x = X.p i x :=
  (read 0 i x).symm

include read in
theorem step (n : ℕ) (i : Fin (size n)) (j : Fin 2) (x : (F (size (n+1))).Space) :
    diagonal L b (n+1) (finProdFinEquiv (i,j)) x =
      X.p j (slice ((lastTable T₀ n).table x) (diagonal L b n i)) := by
  let k := (number (n+1)).symm (finProdFinEquiv (i,j))
  have idx : (number n (Fin.init k),k (Fin.last _)) = (i,j) :=
    (@finProdFinEquiv (size n) 2).injective ((number (n+1)).apply_symm_apply _)
  have left := congrArg Prod.fst idx
  have right := congrArg Prod.snd idx
  change number n (Fin.init k) = i at left
  change k (Fin.last _) = j at right
  symm
  refine split_read T₀ b n k _ _ ?_ ?_ x
  · intro z
    unfold diagonal
    rw [← left,Equiv.symm_apply_apply]
    rfl
  · intro z
    rw [right]
    exact read _ _ _

include read unit in
/-- Before any effect is requested, the tensor normalization rule fixes
the sum of the strings on every vector, even one outside the cone. -/
theorem total (n : ℕ) : ∑ i, diagonal L b n i = (L.tests (size n)).total := by
  induction n with
  | zero =>
    exact (Finset.sum_congr rfl (fun i _ => LinearMap.ext (first D X b read i))).trans
      (JointOutcomes.sum_tests D X)
  | succ n ih =>
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    refine ((@finProdFinEquiv (size n) 2).sum_comp
      (fun i => diagonal L b (n+1) i x)).symm.trans ?_
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => step D X b read n i j x))).trans ?_
    simp only [← LinearMap.sum_apply,JointOutcomes.sum_tests D X]
    rw [← map_sum,← map_sum,ih]
    exact (unit n).total x

include read in
/-- Positivity for all strings, even when no device measures an entire
register. Successively condition on the last bit to retain a vector in
the preceding cone. -/
theorem nonneg (n : ℕ) (i : Fin (size n)) (z) (hz : z ∈ (F (size n)).cone) :
    0 ≤ diagonal L b n i z := by
  induction n with
  | zero =>
    rw [first D X b read i]
    exact (L.tests 2).valid _ (X.test i) z hz
  | succ n ih =>
    obtain ⟨⟨a,c⟩,rfl⟩ := (@finProdFinEquiv (size n) 2).surjective i
    have hn : 1 ≤ size n := Nat.one_le_pow _ _ (by decide)
    have ok := Postselection.slice_mem _ _ _ (L.right (size n) 2 hn (by decide))
      (LaboratoryPairs.reverse_odds L _ _) z hz _ (X.test c)
    have eq := (step D X b read n a c z).trans (JointProducts.read_swap _ _ _)
    exact eq.symm ▸ ih a _ ok

include read in
/-- Pull positivity back to matrix entries for all simultaneously
measured words. -/
theorem diagonal_nonneg (n : ℕ) (x) (hx : x ∈ (O₀ (size n)).states) (i : Bits (n+1)) :
    0 ≤ (matrix T₀ b n x i i).re := by
  have h := nonneg D X b read n (number n i) x hx.1
  unfold diagonal at h
  rw [Equiv.symm_apply_apply] at h
  exact h

include read unit in
/-- The tensor calibration identifies the normalized states without
postulating a collective readout. -/
theorem states (n : ℕ) : (O₀ (size n)).states = preparations T₀ b n := by
  have e : (L.tests (size n)).total = weight T₀ b n := by
    apply LinearMap.ext
    intro z
    rw [← total D X b read unit,LinearMap.sum_apply,← (number n).sum_comp]
    change _ = (matrix T₀ b n z).trace.re
    rw [Matrix.trace,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by
      unfold diagonal
      rw [Equiv.symm_apply_apply]
      rfl
  change {z ∈ (F (size n)).cone | (L.tests (size n)).total z = 1} = _
  rw [e]
  rfl

include read unit in
/-- Every binary word has a deterministic product input. -/
theorem corners (n : ℕ) (j : Fin (size n)) :
    ∃ x ∈ (O₀ (size n)).states, ∀ i, diagonal L b n i x = if i = j then 1 else 0 := by
  induction n with
  | zero =>
    refine ⟨_,X.state j,fun i => (first D X b read i _).trans (X.exact_on i j)⟩
  | succ n ih =>
    obtain ⟨⟨k,l⟩,rfl⟩ := (@finProdFinEquiv (size n) 2).surjective j
    obtain ⟨y,hy,eq⟩ := ih k
    obtain ⟨z,hz,tensor⟩ := Laboratory.independent L (size n) 2
      (Nat.one_le_pow _ _ (by decide)) (by decide) y hy.1 _ (X.state l).1
    refine ⟨z,⟨hz,?_⟩,?_⟩
    · change (L.tests (size n * 2)).total z = 1
      rw [← (unit n).total,tensor,slice_product,show (L.tests (size n)).total y = 1 from hy.2,
        one_smul]
      exact (X.state l).2
    · intro i
      obtain ⟨⟨a,c⟩,rfl⟩ := (@finProdFinEquiv (size n) 2).surjective i
      refine (step D X b read n a c z).trans ?_
      rw [show (lastTable T₀ n).table z = _ from tensor,slice_product,
        map_smul,smul_eq_mul,eq,X.exact_on]
      change _ = if @finProdFinEquiv (size n) 2 (a,c) = finProdFinEquiv (k,l)
        then (1 : ℝ) else 0
      by_cases h : a = k <;> by_cases g : c = l <;> simp [h,g]

include read unit in
/-- At one fixed register size the sole remaining question is whether
its diagonal functionals are available. No smaller register readouts
are required for this equivalence. -/
theorem register_iff (n : ℕ) :
    (∃ Q : Complete (O₀ (size n)) (size n),
      ∀ i x, Q.p (number n i) x = (matrix T₀ b n x i i).re) ↔
    ∀ j, diagonal L b n j ∈ (O₀ (size n)).effects := by
  constructor
  · rintro ⟨Q,hQ⟩ j
    have eq : Q.p j = diagonal L b n j := by
      apply LinearMap.ext
      intro z
      have h := hQ ((number n).symm j) z
      rw [Equiv.apply_symm_apply] at h
      exact h
    exact eq ▸ Q.test j
  · intro tests
    choose x hx pick using corners D X b read unit n
    refine ⟨⟨x,diagonal L b n,hx,tests,fun i j => pick j i,?_⟩,?_⟩
    · intro y hy
      rw [← LinearMap.sum_apply,total D X b read unit]
      exact hy.2
    · intro i y
      change diagonal L b n (number n i) y = _
      unfold diagonal
      rw [Equiv.symm_apply_apply]
      rfl

open LevelFace

/-- Positions with a prescribed last bit. The first n+1 bits are free. -/
def port (n : ℕ) (c : Fin 2) : Fin (size n) ↪ Bits (n+2) where
  toFun i := (number (n+1)).symm (finProdFinEquiv (i,c))
  inj' := by
    intro i j h
    exact congrArg Prod.fst ((@finProdFinEquiv (size n) 2).injective
      ((number (n+1)).symm.injective h))

theorem separate (n : ℕ) : (inclusion (port n 0))ᴴ * inclusion (port n 1) = 0 := by
  have ne (i j : Fin (size n)) : port n 1 j ≠ port n 0 i := by
    intro h
    have e := (@finProdFinEquiv (size n) 2).injective ((number (n+1)).symm.injective h)
    exact one_ne_zero (congrArg Prod.snd e)
  ext i j
  simp [Matrix.mul_apply,LevelFace.inclusion]
  exact ne i j

include read unit in
/-- The marginal on the last bit is the trace of a half-size block,
including on inputs correlated with all preceding bits. -/
theorem block_trace (n : ℕ) (c : Fin 2) (z : (F (size (n+1))).Space) :
    (block (port n c) (matrix T₀ b (n+1) z)).trace.re =
    X.p c (slice ((lastTable T₀ n).table z) (L.tests (size n)).total) := by
  rw [Matrix.trace,Complex.re_sum,← total D X b read unit n,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : (block (port n c) (matrix T₀ b (n+1) z)) i i =
      matrix T₀ b (n+1) z (port n c i) (port n c i) := by
    simp [block_apply,LevelFace.inclusion,Matrix.mul_apply]
  exact (congrArg Complex.re hd).trans (step D X b read n i c z)
end FiniteRecords
end
end Theory
