import FromAxioms.TimeLayers

/-!
# Disintegration in the transfer Hilbert space

Testing against all sharp sources determines an average of such
sources. The vector of an ordinary packet is the integral of the
vectors of its time sections, even with overlapping time supports.
-/
namespace FromAxioms.TimePackets
open Filter Topology MeasureTheory Complex
open SectionDecay (Times Tests q)
open TimeLayers (positive layer vector source)
open SliceLift (ket)
open SliceSources (Source)
open FieldProducts (Packet obs)
open BulkSymmetry (Motion mirror)
open SmearFourth (Weak)
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open BulkPackets (Slab)
open SharpAnalytic (tube vec)
open SharpEuclidean (gapsR)
open FiniteTube (axis)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht)

def ordinary (ht : Weak t) (u : Packet) : Source ht :=
  ⟨obs ht u,SlabSpace.local_packet u,SliceSources.packet ht u⟩

theorem packet (u : Packet) : ket A (ordinary ht u) = FieldProducts.ket A u := by
  apply tendsto_nhds_unique _ (tendsto_const_nhds (f := atTop (α := ℕ)))
  apply SliceLift.ket_limit A (v := fun _ => u)
  simp [ordinary]

theorem on_axis (F : Tests k) {s : Times k} (p : axis s ∈ tube k) :
    vec A (axis s) (q s F) = layer A F s := by
  have h := SharpEuclidean.axis_mem p
  have e (i : Fin k) : SliceChain.fill (gapsR s) (some i) =
      -(TimeGaps.gaps (-(0:ℂ)*I) (axis s) i).im := by
    simp [gapsR,SliceChain.fill]
  rw [SharpAnalytic.read A p,SharpEuclidean.gaps_axis,SliceTube.identify A _ _ h,
    SliceTube.euclidean,layer]
  apply SliceLift.equivalent
  have b := SliceOrdinary.assembled ht (gapsR s) (fun i => (h i).le)
    (SliceMaps.word some (q s F))
  rw [SharpEuclidean.product ht _ _ _ s _ e] at b
  rw [TimeLayers.raw ht F (fun i => (SharpWard.positive p i).le)]
  exact b

theorem evaluate (u : Packet) (x : Source ht) (s : Times u.length) :
    ⟪ket A x,vector A u.f s⟫_ℂ =
      TimeDisintegration.value ht u.f (Motion.act ht mirror x.val) s := by
  by_cases p : s ∈ positive u.length
  · rw [vector,Set.indicator_of_mem p,layer,SliceLift.matrix,PositiveTime.symm,
      PositiveTime.pairing,TimeLayers.raw ht _ p,mul_comm]
    rfl
  rw [vector,Set.indicator_of_notMem p,inner_zero_right]
  obtain ⟨i,b⟩ := not_forall.mp (show ¬∀ i, 0 ≤ s i from p)
  obtain ⟨_,e⟩ := u.slab i
  exact (TimeDisintegration.absent ht (F := u.f) _ (s := s) (i := i)
    (fun y => by_contra fun a => b (e (s i,y) a).1)).symm

theorem weak (u : Packet) (x : Source ht) :
    ⟪ket A x,∫ s, vector A u.f s⟫_ℂ = ⟪ket A x,FieldProducts.ket A u⟫_ℂ := by
  rw [← integral_inner (TimeLayers.integrable A u.slab),← packet,SliceLift.matrix,
    PositiveTime.symm,PositiveTime.pairing,mul_comm]
  simp_rw [evaluate A u]
  exact TimeDisintegration.equality ht (TimeLayers.compact u.slab) _

private theorem subtract {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z : H} (p : ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ) : ⟪x-y,z⟫_ℂ = 0 := by
  apply inner_eq_zero_symm.mp
  rw [inner_sub_right,p,sub_self]

private theorem compare {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} (p : ⟪x-y,x⟫_ℂ = 0) (q : ⟪x-y,y⟫_ℂ = 0) : x = y := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,p,q,sub_zero]

theorem integral (u : Packet) :
    (∫ s, vector A u.f s) = FieldProducts.ket A u := by
  let d := (∫ s, vector A u.f s) - FieldProducts.ket A u
  have b (x : Source ht) : ⟪d,ket A x⟫_ℂ = 0 := subtract (weak A u x)
  have h (s : Times u.length) : ⟪d,vector A u.f s⟫_ℂ = 0 := by
    by_cases p : s ∈ positive u.length
    · rw [vector,Set.indicator_of_mem p]
      exact b _
    rw [vector,Set.indicator_of_notMem p,inner_zero_right]
  have j : ⟪d,∫ s, vector A u.f s⟫_ℂ = 0 := by
    rw [← integral_inner (TimeLayers.integrable A u.slab)]
    simp only [h,integral_zero]
  have m := b (ordinary ht u)
  rw [packet] at m
  exact compare j m

end
end FromAxioms.TimePackets
