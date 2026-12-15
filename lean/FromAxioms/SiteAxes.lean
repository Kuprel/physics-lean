import FromAxioms.RegisterModel

/-!
# Consistent one-site coordinates along a star

The first port always uses the original axes. Every other site plugs
into the second port and uses its possibly reflected axes. The choices
are made once, independently of the register size.
-/
namespace FromAxioms.SiteAxes
open Matrix StateCount QuantumCone BitCoords PairTables ThreeDimensions TwoBits
open QuantumReadings ManyTables PairWigner RegisterModel Metric Set
noncomputable section
open scoped Classical

local notation "D" => (Coord 2 → ℝ)
local notation "W" => aboutPole (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ)

def reflect : D ≃ₗ[ℝ] D where
  toFun v := W *ᵥ v
  invFun v := W *ᵥ v
  left_inv v := by simp only [Matrix.mulVec_mulVec,PairStates.F_mul,one_mulVec]
  right_inv v := by simp only [Matrix.mulVec_mulVec,PairStates.F_mul,one_mulVec]
  map_add' _ _ := Matrix.mulVec_add ..
  map_smul' _ _ := Matrix.mulVec_smul ..

theorem reflect_ball : ⇑reflect '' unitBall 2 = unitBall 2 := by
  have ht : Wᵀ = W := by
    ext i j
    rcases i with _|i <;> rcases j with _|j <;>
      simp [aboutPole]
    fin_cases i <;> fin_cases j <;> simp
  ext x
  rw [LinearEquiv.image_eq_preimage_symm,mem_preimage]
  change (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ 1 ↔ x ⬝ᵥ x ≤ 1
  rw [dotProduct_mulVec_swap,ht,Matrix.mulVec_mulVec,PairStates.F_mul,one_mulVec]

def axis (J : Chart) (i : ℕ) : D ≃ₗ[ℝ] D :=
  if i = 0 ∨ J = LinearEquiv.refl ℝ _ then LinearEquiv.refl ℝ _ else reflect

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} {F : ℕ → StateCount.System}

/-- Affine coordinates become linear when the weight is included. -/
def lift (K : V ≃ᵃ[ℝ] D) : (ℝ × V) ≃ₗ[ℝ] (ℝ × D) where
  toFun z := (z.1,K.linear z.2 + z.1 • K 0)
  invFun z := (z.1,K.linear.symm (z.2 - z.1 • K 0))
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [add_smul]; abel
  map_smul' c z := by simp [mul_smul,smul_add]

def sites (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
    (K : V ≃ᵃ[ℝ] D) (J : Chart) : Sites F := fun i =>
  let e := (LinearEquiv.refl ℝ ℝ).prodCongr ((axis J i).trans labels.symm)
  let h : (interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
  ((bitEquiv C hi).trans (lift K)).trans (e.trans (bitEquiv blochChart h).symm)

theorem aligned (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
    (K : V ≃ᵃ[ℝ] D) (J : Chart) : Aligned C K (sites C hi K J) := by
  intro i
  refine ⟨(axis J i).toAffineEquiv,?_,?_,?_⟩
  · change ⇑(axis J i) '' unitBall 2 = _
    unfold axis
    split
    · change id '' _ = _; rw [Set.image_id]
    · exact reflect_ball
  · change axis J i (pole 2) = _
    unfold axis
    split
    · rfl
    · exact aboutPole_mulVec_pole _
  · intro x a hx
    let h : (interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).Nonempty :=
      ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
    let B := bitEquiv blochChart h
    let e := (LinearEquiv.refl ℝ ℝ).prodCongr ((axis J i).trans labels.symm)
    change B (B.symm (e (lift K (C.coords x)))) = _
    rw [B.apply_symm_apply,hx]
    have eq : lift K (1,a) = (1,K a) := by
      change ((1 : ℝ),K.linear a + (1 : ℝ) • K 0) = _
      rw [one_smul]
      exact congrArg (fun v => ((1 : ℝ),v)) (congrFun K.toAffineMap.decomp a).symm
    rw [eq]
    rfl

end
end FromAxioms.SiteAxes
