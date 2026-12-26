import math.PairCoordinates
import math.RegisterExchange

/-!
# A represented pair action supplies the base case

Each member of the pair group is represented by a physical device by
construction. At weight one its action agrees with the measured triple.
Equality of trace and all Pauli readings identifies the output even if
the register chart has not yet been shown to preserve positivity.
-/
namespace Theory.PairCoordinates
noncomputable section
open StateCount PairTables QuantumCone ManyTables ManyBitPauli ThreeDimensions
open TwoBits Matrix BitCoords PairWigner PairGates QuantumReadings IdlePlacement
open PairPauli ModelOperations LocalExperiments StateAutomorphisms
open scoped TensorProduct Kronecker ComplexOrder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group H] {S : Set V} {F : ℕ → StateCount.System}
  (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
  (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : Chart) (T : Tables F)
local notation "B" => SiteAxes.sites C hi K J
local notation "L" => lastTable T 0
local notation "A" => assemble T B 1

omit [FiniteDimensional ℝ V] in
theorem product_matrix {x : (F 4).Space} {a : Fin 2 → BitMat}
    (hx : matrix T B 1 x = piKron a) :
    unpack (A x) = a 0 ⊗ₖ a 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have eq := congrArg (fun X : Register 2 => X ![i,j] ![k,l]) hx
  rw [entry,piKron_apply,Fin.prod_univ_two] at eq
  exact eq

variable (D : PairAction C (lastTable T 0) H)

theorem output (ho : Orientation J) (g : H) (x : (F 4).Space) {Y : Mat}
    (hx : total C L x = 1) (hy : Y ∈ densities Index)
    (run : onTriples C L K hi D g (point J (unpack (A x))) = point J Y) :
    unpack (A (D.act g x)) = Y := by
  apply eq_of_blochPair_eq (unpack_hermitian _) hy.1.isHermitian
  · rw [trace C hi K J T,D.weight,hx,Complex.ofReal_one,hy.2]
  · rw [← triple C hi K J T ho]
    rw [point,point,← triple C hi K J T ho,J.symm_apply_apply,
      onTriples_apply _ _ _ _ _ _ hx] at run
    rw [run,J.apply_symm_apply]

/-- No assumptions on the availability of any multi-bit register
devices other than the actual two-bit group in the premise. -/
theorem base (ho : Orientation J) {O : Operations (F 4).Space}
    (physical : ∀ g, (D.act g).toLinearMap ∈ O.changes) :
    LocalUse T B 1 (PairTables.pairGroup (H := H) C (lastTable T 0) K hi D) J O := by
  intro j hj R hr
  have eq : j = 1 := by fin_cases j <;> first | rfl | contradiction
  subst j
  obtain ⟨g,rfl⟩ := hr
  refine ⟨(D.act g).toLinearMap,physical g,fun a ha Y hy run x hx => ?_⟩
  have product := product_matrix C hi K J T hx
  have hx1 : total C L x = 1 := by
    rw [weight C hi K J T,product,(PairGroup.product_mem (ha 0) (ha 1)).2,Complex.one_re]
  have h := output C hi K J T D ho g x hx1 hy (by rw [product]; exact run)
  ext i k
  rw [RegisterExchange.pair_entry,entry,LinearEquiv.coe_toLinearMap,h]

end
end Theory.PairCoordinates
