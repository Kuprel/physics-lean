import math.RegisterInteractions

/-!
# Exact and finite-alphabet synthesis on a register

On each wire use the eight gates exp(±iP) with P in {I, X, Y, Z}.
Allow controlled flips on ordered pairs of distinct wires. The irrational
ratio of the period 2π to 1 makes the fixed steps dense in every
required one-parameter group. Errors are in the Euclidean operator norm.
-/
namespace Theory.RegisterCircuit
open Matrix ManyBitPauli Universal
open Complex (I)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {m : ℕ} {U : Register m}

/-- An arbitrary one-qubit gate on one wire or a controlled flip. -/
def elementary (m : ℕ) : Set (Register m) :=
  {V | (∃ i : Fin m, ∃ W : BitMat, Wᴴ * W = 1 ∧ V = place i W) ∨
       (∃ i j : Fin m, i ≠ j ∧ V = cnot i j)}

theorem elementary_unitary (h : U ∈ elementary m) : Uᴴ * U = 1 := by
  rcases h with ⟨i,W,hw,rfl⟩ | ⟨i,j,hij,rfl⟩
  · rw [place_star,place_mul,hw,place_one]
  rw [cnot_star hij,cnot_square hij]

theorem exact_synthesis [NeZero m] (hu : Uᴴ * U = 1) :
    ∃ L : List (Register m), (∀ V ∈ L, V ∈ elementary m) ∧ L.prod = U := by
  have h : Generates (Submonoid.closure (elementary m)) := by
    constructor
    · intro i a t
      exact Submonoid.subset_closure (Or.inl ⟨i,_,rotation_unitary a t,rfl⟩)
    · intro i j hij
      exact Submonoid.subset_closure (Or.inr ⟨i,j,hij,rfl⟩)
  exact Submonoid.exists_list_of_mem_closure (h.all hu)

/-- The fixed alphabet is independent of the requested tolerance. -/
def alphabet (m : ℕ) : Set (Register m) :=
  {V | (∃ i : Fin m, ∃ a : Fin 4, ∃ t ∈ ({1,-1} : Set ℝ), V = place i (rotation a t)) ∨
       (∃ i j : Fin m, i ≠ j ∧ V = cnot i j)}

theorem finite_alphabet (m : ℕ) : (alphabet m).Finite := by
  let f : Fin m × Fin 4 × Bool → Register m :=
    fun p => place p.1 (rotation p.2.1 (if p.2.2 then 1 else -1))
  let g : Fin m × Fin m → Register m := fun p => cnot p.1 p.2
  apply ((Set.finite_range f).union (Set.finite_range g)).subset
  rintro V (⟨i,a,t,ht,rfl⟩ | ⟨i,j,_,rfl⟩)
  · rcases ht with rfl | ht
    · exact Or.inl ⟨(i,a,true),rfl⟩
    · rw [Set.mem_singleton_iff] at ht
      subst t
      exact Or.inl ⟨(i,a,false),rfl⟩
  exact Or.inr ⟨(i,j),rfl⟩

theorem alphabet_elementary (m : ℕ) : alphabet m ⊆ elementary m := by
  rintro V (⟨i,a,t,_,rfl⟩ | h)
  · exact Or.inl ⟨i,_,rotation_unitary a t,rfl⟩
  exact Or.inr h

def words (m : ℕ) := Submonoid.closure (alphabet m)

theorem rotation_add (a : Fin 4) (s t : ℝ) :
    rotation a (s+t) = rotation a s * rotation a t := by
  unfold rotation
  rw [Complex.ofReal_add,add_smul,Matrix.exp_add_of_commute _ _
    (((Commute.refl (I • pauli4 a)).smul_left _).smul_right _)]

theorem period (a : Fin 4) : rotation a (2*Real.pi) = 1 ∧ rotation a (-(2*Real.pi)) = 1 := by
  simp [rotation_formula,Real.cos_two_pi,Real.sin_two_pi]

theorem generated_angles (i : Fin m) (a : Fin 4) {t : ℝ}
    (ht : t ∈ AddSubgroup.closure ({2*Real.pi,1} : Set ℝ)) :
    place i (rotation a t) ∈ words m ∧ place i (rotation a (-t)) ∈ words m := by
  induction ht using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · rw [(period a).1,(period a).2,place_one]
      exact ⟨one_mem _,one_mem _⟩
    · rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨Submonoid.subset_closure (Or.inl ⟨i,a,1,by simp,rfl⟩),
        Submonoid.subset_closure (Or.inl ⟨i,a,-1,by simp,rfl⟩)⟩
  | zero =>
    simp only [neg_zero,rotation,Complex.ofReal_zero,zero_smul,NormedSpace.exp_zero,place_one]
    exact ⟨one_mem _,one_mem _⟩
  | add x y _ _ hx hy =>
    rw [neg_add,rotation_add,rotation_add,← place_mul,← place_mul]
    exact ⟨mul_mem hx.1 hy.1,mul_mem hx.2 hy.2⟩
  | neg x _ hx =>
    rw [neg_neg]
    exact ⟨hx.2,hx.1⟩

theorem dense_angles : Dense (AddSubgroup.closure ({2*Real.pi,1} : Set ℝ) : Set ℝ) := by
  rw [dense_addSubgroupClosure_pair_iff,div_one]
  simpa using irrational_pi.natCast_mul (m := 2) (by decide)

theorem approximable (m : ℕ) : Generates (words m).topologicalClosure := by
  constructor
  · intro i a t
    have hc : Continuous (fun s => place i (rotation a s)) := by
      simp_rw [place_rotation,TwoQubitGroup.exp_involution (string_hermitian _) (string_square _)]
      fun_prop
    have h := (words m).isClosed_topologicalClosure.preimage hc
    refine closure_minimal (s := (AddSubgroup.closure ({2*Real.pi,1} : Set ℝ) : Set ℝ))
      ?_ h (dense_angles t)
    intro x hx
    exact (words m).le_topologicalClosure (generated_angles i a hx).1
  · intro i j hij
    exact (words m).le_topologicalClosure (Submonoid.subset_closure (Or.inr ⟨i,j,hij,rfl⟩))

theorem approximate [NeZero m] (hu : Uᴴ * U = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (Register m), (∀ V ∈ L, V ∈ alphabet m) ∧ ‖U - L.prod‖ < ε := by
  have h : U ∈ closure (words m : Set (Register m)) := (approximable m).all hu
  obtain ⟨V,hv,d⟩ := Metric.mem_closure_iff.mp h ε hε
  obtain ⟨L,hL,rfl⟩ := Submonoid.exists_list_of_mem_closure (s := alphabet m) hv
  exact ⟨L,hL,by rwa [dist_eq_norm] at d⟩

theorem compact_unitaries (m : ℕ) : IsCompact {U : Register m | Uᴴ * U = 1} := by
  have hc : IsClosed {U : Register m | Uᴴ * U = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : Register m) 1).of_isClosed_subset hc
  intro U h
  have u : U ∈ unitary (Register m) := ⟨h,mul_eq_one_comm.mp h⟩
  rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary u]

/-- For fixed size and tolerance a single word-length bound suffices
for all target unitaries. This is an existence bound. -/
theorem uniform_bound (m : ℕ) [NeZero m] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ U : Register m, Uᴴ * U = 1 → ∃ L : List (Register m),
      L.length ≤ N ∧ (∀ V ∈ L, V ∈ alphabet m) ∧ ‖U - L.prod‖ < ε := by
  let Word := {L : List (Register m) // ∀ V ∈ L, V ∈ alphabet m}
  let balls (L : Word) := Metric.ball L.val.prod ε
  have h : {U : Register m | Uᴴ * U = 1} ⊆ ⋃ L : Word, balls L := by
    intro U hu
    obtain ⟨L,hl,hd⟩ := approximate hu hε
    apply Set.mem_iUnion.mpr
    exact ⟨⟨L,hl⟩,Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
  obtain ⟨F,hF⟩ := (compact_unitaries m).elim_finite_subcover balls (fun _ => Metric.isOpen_ball) h
  refine ⟨F.sup (fun L => L.val.length),fun U hu => ?_⟩
  obtain ⟨L,hl,hd⟩ := Set.mem_iUnion₂.mp (hF hu)
  exact ⟨L.val,Finset.le_sup (f := fun W : Word => W.val.length) hl,L.property,
    by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hd⟩

theorem state_error {V : Register m} {ε : ℝ} (he : ‖U - V‖ < ε)
    (x : EuclideanSpace ℂ (Bits m)) (hx : ‖x‖ ≤ 1) :
    ‖toEuclideanLin U x - toEuclideanLin V x‖ < ε := by
  have h : ‖toEuclideanLin (U-V) x‖ ≤ ‖U - V‖ * ‖x‖ := Matrix.l2_opNorm_mulVec _ x.ofLp
  rw [map_sub,LinearMap.sub_apply] at h
  exact lt_of_le_of_lt (h.trans (mul_le_of_le_one_right (norm_nonneg _) hx)) he

/-- With no wires, a matrix is a scalar. The empty circuit suffices
up to this phase. Exact synthesis on the register requires a wire. -/
theorem zero_wires (U : Register 0) (hu : Uᴴ * U = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • ([] : List (Register 0)).prod := by
  have h : U = U 0 0 • (1 : Register 0) := by
    ext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one]
  refine ⟨U 0 0,?_,h⟩
  have e := CStarRing.norm_of_mem_unitary (U := U)
    (show U ∈ unitary (Register 0) from ⟨hu,mul_eq_one_comm.mp hu⟩)
  rwa [h,norm_smul,norm_one,mul_one] at e

end
end Theory.RegisterCircuit
