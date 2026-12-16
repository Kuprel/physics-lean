import FromAxioms.BraidPresentation

/-!
# The planar exchange phase

An elementary positive exchange turns the relative position of two
neighbours counterclockwise through half a turn. Every other particle
stays put. After transporting to any base configuration, evaluation on
one such exchange identifies the unitary characters with the circle.
-/

namespace FromAxioms.PlanarExchange

open ParticleConfigurations PositiveBraids PlanarCharts PlanarMotions
open ExchangePhases BraidPresentation
noncomputable section

variable {n : ℕ}

/-- For a neighbouring swap the pair shares an abscissa halfway along
the motion. The particle originally on the left passes below the other. -/
private def middle (v : Rank n) : Positions n := fun k =>
  !₂[(((k.val : ℝ) + (v k).val) / 2), (((k.val : ℝ) - (v k).val) / 2)]

private theorem half_inside (v a : Rank n) (ha : a = 1 ∨ a = v) :
    segment ℝ (row a).val (middle v) ⊆ zone v := by
  rintro _ ⟨r,s,hr,hs,e,rfl⟩
  rcases hs.eq_or_lt with t|hs
  · subst s
    simp at e
    simpa [e] using row_mem a v
  intro i j h
  have hv : ((v i).val : ℝ) < (v j).val := Nat.cast_lt.mpr h
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hi : i < j
  · left
    have ha' : ((a i).val : ℝ) < (a j).val := by
      rcases ha with rfl|rfl
      · exact Nat.cast_lt.mpr hi
      · exact hv
    have u : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hi
    apply ne_of_lt
    refine add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha'.le hr)
      (mul_lt_mul_of_pos_left ?_ hs)
    change ((i.val : ℝ) + (v i).val) / 2 < ((j.val : ℝ) + (v j).val) / 2
    linarith
  · right
    have u : (j.val : ℝ) ≤ i.val := Nat.cast_le.mpr (le_of_not_gt hi)
    refine add_lt_add_of_le_of_lt (le_refl (r * 0)) (mul_lt_mul_of_pos_left ?_ hs)
    change ((j.val : ℝ) - (v j).val) / 2 < ((i.val : ℝ) - (v i).val) / 2
    linarith

private def halfway (v : Rank n) : Config n :=
  ⟨middle v, zone_inj (half_inside v 1 (.inl rfl) (right_mem_segment _ _ _))⟩

private def leg (v a : Rank n) (ha : a = 1 ∨ a = v) : Path (row a) (halfway v) :=
  straight _ _ (fun _ h => zone_inj (half_inside v a ha h))

def elementary (i : Fin n) : Path (row 1) (row (step i)) :=
  (leg (step i) 1 (.inl rfl)).trans (leg (step i) (step i) (.inr rfl)).symm

private theorem leg_inside (v a : Rank n) (ha : a = 1 ∨ a = v) : Inside v (leg v a ha) :=
  straight_in (x := row a) (y := halfway v) (half_inside v a ha)

theorem elementary_inside (i : Fin n) : Inside (step i) (elementary i) :=
  (leg_inside (step i) 1 (.inl rfl)).join (leg_inside (step i) (step i) (.inr rfl)).rev

private theorem leg_fixed (v a : Rank n) (ha : a = 1 ∨ a = v) (k : Fin (n+1))
    (hk : v k = k) (t) : (leg v a ha t).val k = (row 1).val k := by
  have h : a k = k := by rcases ha with rfl|rfl <;> first | exact hk | rfl
  have hm : middle v k = (row 1).val k := by
    simp [middle, hk, row, add_self_div_two]
  have hr : (row a).val k = (row 1).val k := by simp [row,h]
  change Path.segment (row a).val (middle v) t k = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, hm, hr, ← add_smul, sub_add_cancel, one_smul]

theorem others_fixed (i : Fin n) {k : Fin (n+1)} (h : k ≠ i.castSucc) (g : k ≠ i.succ)
    (t) : (elementary i t).val k = (row 1).val k := by
  have hk : step i k = k := Equiv.swap_apply_of_ne_of_ne h g
  unfold elementary
  rw [Path.trans_apply]
  split
  · exact leg_fixed (step i) 1 (.inl rfl) k hk _
  · exact leg_fixed (step i) (step i) (.inr rfl) k hk (unitInterval.symm _)

theorem elementary_generator (i : Fin n) :
    artin n (loop (Path.Homotopic.Quotient.mk (elementary i))) = crossing i := by
  rw [(elementary_inside i).unique (positive_in 1 (step i))]
  exact artin_positive i

abbrev GroupAt (x : Config n) := FundamentalGroup (Unordered (n+1) Plane) (forget x)

/-- Move the standard row to the specified configuration. -/
def fromRow (x : Config n) : Loops n ≃* GroupAt x :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath
    (((approach x).map covering.continuous).cast (same_row (order x)).symm rfl)

/-- For any positive number of points and any starting configuration,
the fundamental group of the unordered plane is the Artin braid group. -/
def planar (x : Config n) : GroupAt x ≃* Braid (n+1) :=
  (fromRow x).symm.trans (artin n)

def exchange (x : Config n) (i : Fin n) : GroupAt x :=
  fromRow x (loop (Path.Homotopic.Quotient.mk (elementary i)))

theorem planar_exchange (x : Config n) (i : Fin n) :
    planar x (exchange x i) = crossing i := by
  rw [planar, exchange, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact elementary_generator i

/-- The value on one positive exchange completely determines a
one-dimensional unitary representation, and every phase occurs. -/
def planarCharacters (x : Config (n+1)) : (GroupAt x →* Circle) ≃ Circle :=
  (planar x).monoidHomCongrLeft.toEquiv.trans (braidCharacters n)

theorem planar_phases (x : Config (n+1)) (χ : GroupAt x →* Circle) (i : Fin (n+1)) :
    χ (exchange x i) = planarCharacters x χ := by
  have e : (planar x).symm (crossing i) = exchange x i := by
    rw [← planar_exchange x i, MulEquiv.symm_apply_apply]
  rw [← e]
  exact common_phase (χ.comp (planar x).symm.toMonoidHom) i

theorem unique_phase (x : Config (n+1)) (u : Circle) :
    ∃! χ : GroupAt x →* Circle, ∀ i : Fin (n+1), χ (exchange x i) = u := by
  refine ⟨(planarCharacters x).symm u, fun i => ?_, fun χ h => ?_⟩
  · rw [planar_phases, Equiv.apply_symm_apply]
  · apply (planarCharacters x).injective
    rw [Equiv.apply_symm_apply, ← planar_phases x χ 0, h]

end
end FromAxioms.PlanarExchange
