import FromAxioms.WilsonCharacter

/-!
# Rectangular Wilson loops in axial gauge

Index the plaquettes in a projected rectangle by ι, and the parallel planes
by Z. In tree gauge the vertical and bottom bonds are identity. Consecutive
horizontal bonds U and U' have plaquette U⁻¹ U'. Using these plaquettes as
coordinates turns the top edge into an ordered product. E carries spectator
bonds. A centre shift at a tile rotates the entire transverse column.
-/
namespace FromAxioms.Wilson
noncomputable section
open MeasureTheory
variable {G n ι Z E : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [Fintype n] [DecidableEq n] [Nonempty n] [DecidableEq ι] [Fintype ι]
  [DecidableEq Z] [Fintype Z] [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
  (R : Colour G n) (z : Z)

abbrev Box (ι Z G E : Type*) := (ι → Z → G) × E

def column (i : ι) : C(Box ι Z G E,ℝ) :=
  ⟨fun p => ∑ y, R.χ (p.1 i y), by fun_prop⟩

def line (l : List ι) : C(Box ι Z G E,G) :=
  ⟨fun p => (l.map fun i => p.1 i z).prod,
    continuous_list_prod _ (fun _ _ => by fun_prop)⟩

def loop (l : List ι) : C(Box ι Z G E,ℝ) := R.χ.comp (line z l)

def shift (i : ι) (b : Z → G) : Box ι Z G E := (fun j => if j = i then b else 1,1)

omit [DecidableEq Z] [Fintype Z] [Fintype ι] [TopologicalSpace E] [IsTopologicalGroup E]
  [TopologicalSpace G] [IsTopologicalGroup G] in
theorem read_shift (i j : ι) (b : Z → G) (p : Box ι Z G E) (y : Z) :
    (shift i b * p).1 j y = if j = i then b y * p.1 j y else p.1 j y := by
  by_cases h : j = i <;> simp [shift,h]

omit [Fintype ι] [DecidableEq Z] [Fintype Z] [IsTopologicalGroup E] in
theorem line_skip {i : ι} {l : List ι} (hi : i ∉ l) (b : Z → G) (p : Box ι Z G E) :
    line z l (shift i b * p) = line z l p := by
  unfold line
  simp only [ContinuousMap.coe_mk]
  congr 1
  exact List.map_congr_left fun j hj => by rw [read_shift,if_neg (by rintro rfl;contradiction)]

omit [Fintype ι] [DecidableEq Z] [Fintype Z] [IsTopologicalGroup E] in
theorem line_hit {i : ι} {l : List ι} (hl : l.Nodup) (hi : i ∈ l)
    {c : G} (hc : ∀ g, Commute c g) (p : Box ι Z G E) :
    line z l (shift i (fun _ => c) * p) = c * line z l p := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
  rw [List.nodup_append,List.nodup_cons] at hl
  have hu : i ∉ u := fun h => hl.2.2 _ h i List.mem_cons_self rfl
  have eq (q : Box ι Z G E) :
      line z (u ++ i :: v) q = line z u q * (q.1 i z * line z v q) := by
    simp [line]
  rw [eq,eq p]
  rw [line_skip z hu,line_skip z hl.2.1.1,read_shift,if_pos rfl,
    mul_assoc c,← mul_assoc,← (hc _).eq,mul_assoc]


omit [IsTopologicalGroup G] [Fintype ι] [DecidableEq Z] [Nonempty n] [IsTopologicalGroup E] in
theorem other {i j : ι} (hj : j ≠ i) (b : Z → G) (p : Box ι Z G E) :
    column R j (shift i b * p) = column R j p := by
  simp [column,read_shift,hj]

variable [CompactSpace G] [CompactSpace E] [MeasurableSpace G] [MeasurableSpace E]
  [BorelSpace G] [BorelSpace E] [SecondCountableTopology G] [SecondCountableTopology E]
  (μ : Measure (Box ι Z G E)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [Nonempty n] [DecidableEq Z] in
/-- The untouched part of the integrand is invariant under the central
rotation. Averaging a rotation and its inverse cancels the loop. -/
theorem cancel (l : List ι) (hl : l.Nodup) {i : ι} (hi : i ∈ l)
    (F : C(Box ι Z G E,ℝ)) (hf : ∀ p, F (shift i (fun _ => R.z) * p) = F p) :
    avg μ (loop R z l * F) = 0 := by
  let f := loop R z l * F
  let a : Box ι Z G E := shift i (fun _ => R.z)
  have ha : a⁻¹ = shift i (fun _ => R.z⁻¹) := by
    ext j y
    · by_cases h : j = i <;> simp [a,shift,h]
    · simp [a,shift]
  have key (p : Box ι Z G E) :
      f (a*p) + f (a⁻¹*p) = (2*R.phase.re) * f p := by
    have hv : F (a⁻¹*p) = F p := by
      have hh : F (a*(a⁻¹*p)) = F (a⁻¹*p) := hf _
      rwa [mul_inv_cancel_left,eq_comm] at hh
    change R.χ (line z l (a*p)) * F (a*p) + R.χ (line z l (a⁻¹*p)) * F (a⁻¹*p) =
      _ * (R.χ (line z l p) * F p)
    rw [hv,ha,show F (a*p) = F p from hf p]
    rw [line_hit z hl hi (fun g => (R.central g).inv_left)]
    unfold a
    rw [line_hit z hl hi R.central,← add_mul,R.pair,mul_assoc]
  have h (b : Box ι Z G E) : Integrable (fun p => f (b*p)) μ :=
    (show Continuous fun p => f (b*p) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := congrArg (fun u => ∫ p, u p ∂μ) (funext key)
  dsimp only at he
  rw [integral_add (h a) (h a⁻¹),integral_mul_left_eq_self,integral_mul_left_eq_self,
    integral_const_mul] at he
  change (∫ p, f p ∂μ) = 0
  apply (mul_eq_zero.mp (show (R.phase.re-1)*(∫ p, f p ∂μ) = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr R.charged


omit [Nonempty n] [DecidableEq Z] in
theorem missing (l : List ι) (hl : l.Nodup) (B : C(Box ι Z G E,ℝ))
    (neutral : ∀ i ∈ l, ∀ p, B (shift i (fun _ => R.z) * p) = B p)
    (t : ℝ) (u : Finset ι) (hu : u ⊂ l.toFinset) :
    avg μ (loop R z l * weighted B (column R) u t) = 0 := by
  obtain ⟨i,hi,ho⟩ := Finset.exists_of_ssubset hu
  rw [List.mem_toFinset] at hi
  apply cancel R z μ l hl hi
  intro p
  simp only [weighted,ContinuousMap.mul_apply,ContinuousMap.prod_apply,weight_apply,neutral i hi]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [other R (show j ≠ i by rintro rfl;contradiction)]


end
end FromAxioms.Wilson

/-! ## The surviving coefficient -/
namespace FromAxioms.Wilson
noncomputable section
open MeasureTheory
variable {G n ι Z E : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [Fintype n] [DecidableEq n] [Nonempty n] [DecidableEq ι] [Fintype ι]
  [DecidableEq Z] [Fintype Z] [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
  (R : Colour G n) (z : Z)

def single (i : ι) (z : Z) (g : G) : Box ι Z G E :=
  shift i (fun y => if y = z then g else 1)

omit [Fintype ι] [Fintype Z] [IsTopologicalGroup E] [IsTopologicalGroup G] in
theorem single_cont (i : ι) : Continuous (single (ι := ι) (G := G) (E := E) i z) := by
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro j
  apply continuous_pi
  intro y
  by_cases h : j = i <;> by_cases e : y = z <;> simp [h,e,continuous_const,continuous_id']

variable [CompactSpace G] [CompactSpace E] [MeasurableSpace G] [MeasurableSpace E]
  [BorelSpace G] [BorelSpace E] [SecondCountableTopology G] [SecondCountableTopology E]
  (μ : Measure (Box ι Z G E)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
variable (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  [ν.IsInvInvariant]

omit [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] in
theorem refresh (f : C(Box ι Z G E,ℝ)) (i : ι) :
    avg μ f = ∫ p, ∫ g, f (single i z g * p) ∂ν ∂μ := by
  have h : Integrable (Function.uncurry fun p g => f (single i z g * p)) (μ.prod ν) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact f.continuous.comp (((single_cont z i).comp continuous_snd).mul continuous_fst)
  rw [integral_integral_swap h]
  simp only [integral_mul_left_eq_self,integral_const,probReal_univ,one_smul]
  rfl

omit [Nonempty n] [SecondCountableTopology G] [ν.IsMulRightInvariant] [ν.IsInvInvariant] in
theorem χ_zero : (∫ g, R.χ g ∂ν) = 0 := by
  have h (b : G) : Integrable (fun g => R.χ (b*g)) ν :=
    (show Continuous fun g => R.χ (b*g) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := congrArg (fun u => ∫ g, u g ∂ν) (funext R.pair)
  dsimp only at he
  rw [integral_add (h R.z) (h R.z⁻¹),integral_mul_left_eq_self,integral_mul_left_eq_self,
    integral_const_mul] at he
  apply (mul_eq_zero.mp (show (R.phase.re-1)*(∫ g, R.χ g ∂ν) = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr R.charged

omit [SecondCountableTopology G] in
theorem tile (a d : G) (c : ℝ) :
    (∫ g, R.χ ((g*a)*d) * (R.χ (g*a) + c) ∂ν) = R.coeff ν * R.χ d := by
  rw [integral_mul_right_eq_self (fun g => R.χ (g*d) * (R.χ g + c)) a]
  simp_rw [mul_add,mul_comm (R.χ (_ * d)) (R.χ _)]
  rw [integral_add,R.convolution,integral_mul_const,integral_mul_right_eq_self,χ_zero,
    zero_mul,add_zero]
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop


omit [Nonempty n] [Fintype ι] [IsTopologicalGroup E] [CompactSpace G] [CompactSpace E]
  [MeasurableSpace G] [MeasurableSpace E] [BorelSpace G] [BorelSpace E] [SecondCountableTopology G]
  [SecondCountableTopology E] [IsTopologicalGroup G] in
theorem patch (i : ι) (g : G) (p : Box ι Z G E) :
    column R i (single i z g * p) =
      R.χ (g*p.1 i z) + ∑ y ∈ Finset.univ.erase z, R.χ (p.1 i y) := by
  simp only [column,single,ContinuousMap.coe_mk,read_shift,↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),if_pos rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [if_neg (Finset.mem_erase.mp hy).1,one_mul]

theorem peel {i : ι} {l : List ι} (hi : i ∉ l) :
    avg μ (loop R z (i::l) * ∏ j ∈ (i::l).toFinset, column R j) =
      R.coeff ν * avg μ (loop R z l * ∏ j ∈ l.toFinset, column R j) := by
  rw [refresh z μ ν _ i]
  let D : C(Box ι Z G E,ℝ) := ∏ j ∈ l.toFinset, column R j
  change _ = _ * ∫ p, (loop R z l * D : C(Box ι Z G E,ℝ)) p ∂μ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  have hd (g : G) : D (single i z g * p) = D p := by
    unfold D
    rw [ContinuousMap.prod_apply,ContinuousMap.prod_apply]
    exact Finset.prod_congr rfl fun j hj =>
      other R (by rintro rfl;exact hi (List.mem_toFinset.mp hj)) _ _
  have ht (g : G) :
      loop R z (i::l) (single i z g*p) = R.χ ((g*p.1 i z)*line z l p) := by
    change R.χ ((single i z g*p).1 i z * line z l (single i z g*p)) = _
    simp only [single,line_skip z hi,read_shift,↓reduceIte]
  rw [List.toFinset_cons,Finset.prod_insert (by simpa using hi)]
  change (∫ g, loop R z (i::l) (single i z g * p) *
      (column R i (single i z g * p) * D (single i z g * p)) ∂ν) = _
  simp only [ht,hd,patch,← mul_assoc,integral_mul_const,tile]
  rw [ContinuousMap.mul_apply,← mul_assoc]
  rfl


theorem leading (l : List ι) (hl : l.Nodup) :
    avg μ (loop R z l * ∏ j ∈ l.toFinset, column R j) = R.coeff ν ^ l.length := by
  induction l with
  | nil =>
    have he : loop R z ([] : List ι) = (1 : C(Box ι Z G E,ℝ)) := by
      ext p
      exact R.χ_one
    simp [he,avg_one]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [peel R z μ ν hl.1,ih hl.2,List.length_cons,pow_succ']

open Filter Topology Asymptotics in
theorem area (l : List ι) (hl : l.Nodup) (B : C(Box ι Z G E,ℝ))
    (neutral : ∀ i ∈ l, ∀ p, B (shift i (fun _ => R.z) * p) = B p) :
    (fun t => loopMean μ (loop R z l) B (column R) l.toFinset t - (t*R.coeff ν)^l.length)
      =O[𝓝 (0:ℝ)] (fun t => t^(l.length+1)) := by
  simpa only [List.toFinset_card_of_nodup hl,leading R z μ ν l hl,mul_pow] using
    remainder μ (loop R z l) B (column R) l.toFinset (missing R z μ l hl B neutral)


end
end FromAxioms.Wilson
