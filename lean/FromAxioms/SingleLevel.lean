import FromAxioms.SourceReconstruction

/-!
# The certain face of a binary test has at most one state

Count the product of a one-level system with itself. If a normalized
state exists, the state span has dimension one. Apply A15 to the
complementary outcome of a complete two-outcome readout. No single-face
postulate or exact availability of every affine rule is used.
-/
namespace FromAxioms.SingleLevel
open StateCount ModelOperations Laboratory Reconstruction PairTables
noncomputable section

variable {F : ℕ → System} (T : Laboratory.Tomography F) (L : Labs T)
    (D : Dynamics L)

theorem normalized : (observed D 1).states.Subsingleton := by
  intro x hx y hy
  let w := (L.tests 1).total
  have he : w x = 1 := hx.2
  have hf : w y = 1 := hy.2
  have nz : x ≠ 0 := fun h => by rw [h,map_zero] at he; exact zero_ne_one he
  have pos : 0 < (F 1).count :=
    (Module.finrank_pos_iff_of_free ℝ (F 1).Space).mpr ⟨x,0,nz⟩
  have sq : (F 1).count = (F 1).count * (F 1).count :=
    (tables L 1 1 le_rfl le_rfl).count_product
  have dim : (F 1).count = 1 := Nat.eq_of_mul_eq_mul_right pos (by rw [one_mul,← sq])
  have mem : y ∈ Submodule.span ℝ ({x} : Set (F 1).Space) := by
    rw [(finrank_eq_one_iff_of_nonzero x nz).mp dim]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have cu := congrArg w hc
  rw [map_smul,he,hf,smul_eq_mul,mul_one] at cu
  rwa [cu,one_smul] at hc

/-- At the bit level only the face assertion in A15 is needed. -/
def omission := ∀ (x : Fin 2 → (F 2).Space) (p : Fin 2 → Module.Dual ℝ (F 2).Space),
    (∀ i, x i ∈ (observed D 2).states) → (∀ i, p i ∈ (observed D 2).effects) →
    (∀ i j, p i (x j) = if i = j then 1 else 0) →
    (∀ y ∈ (observed D 2).states, ∑ i, p i y = 1) →
    ∃ j, SourceNode.A15 (observed D 1) (observed D 2) (p 0) j

theorem omitted (h : TestExtension.Subspaces (observed D)) : omission T L D := by
  intro x p hx hp ht hs
  obtain ⟨j,hj,_⟩ := h 1 le_rfl x p hx hp ht hs
  exact ⟨j,hj⟩

theorem certain (face : omission T L D)
    (e : Module.Dual ℝ (F 2).Space) (he : e ∈ (observed D 2).effects)
    {x : (F 2).Space} (hx : x ∈ (observed D 2).states) (ex : e x = 0) :
    {y ∈ (observed D 2).states | e y = 1}.Subsingleton := by
  intro y hy z hz
  let u := (L.tests 2).total
  let p : Fin 2 → Module.Dual ℝ (F 2).Space := ![u-e,e]
  let v : Fin 2 → (F 2).Space := ![x,y]
  have total (a) (ha : a ∈ (observed D 2).states) : u a = 1 := ha.2
  have hv : ∀ i, v i ∈ (observed D 2).states := by
    intro i
    fin_cases i
    · exact hx
    · exact hy.1
  have hp : ∀ i, p i ∈ (observed D 2).effects := by
    intro i
    fin_cases i
    · exact (L.tests 2).complement _ he
    · exact he
  have hm : ∀ i j, p i (v j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p,v,ex,hy.2,total x hx,total y hy.1]
  have hs : ∀ a ∈ (observed D 2).states, ∑ i, p i a = 1 := by
    intro a ha
    simp [Fin.sum_univ_two,p,total a ha]
  obtain ⟨j,_,image⟩ := face v p hv hp hm hs
  have sub := (normalized T L D).image j
  rw [image] at sub
  exact sub ⟨hy.1,by simp [p,total y hy.1,hy.2]⟩ ⟨hz.1,by simp [p,total z hz.1,hz.2]⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set V}
  (C : WeightedChart (F 2) S)

theorem lift (cal : Calibrated T L C) {a : V} (ha : a ∈ S) :
    ∃ x ∈ (observed D 2).states, C.coords x = (1,a) := by
  obtain ⟨x,hx,eq⟩ := C.image.symm.subset
    (show ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ S, ((1:ℝ),a) = t • ((1:ℝ),v)
      from ⟨1,zero_le_one,a,ha,(one_smul _ _).symm⟩)
  have hn : x ≠ 0 := by
    intro hz
    rw [hz,map_zero] at eq
    exact zero_ne_one (congrArg Prod.fst eq : (0:ℝ) = 1)
  obtain ⟨y,hy,he⟩ := Apart.normalize (L.tests 2).weight hx hn
  rw [he,map_smul] at eq
  have ht := congrArg Prod.fst eq
  simp only [Prod.smul_fst,cal y hy,smul_eq_mul,mul_one] at ht
  rw [ht,one_smul] at eq
  exact ⟨y,hy,eq⟩

theorem single (face : omission T L D) (cal : Calibrated T L C) :
    Laboratory.Single L C := by
  rintro e he ⟨a,ha,ea⟩ b ⟨hb,eb⟩ c ⟨hc,ec⟩
  obtain ⟨x,hx,ex⟩ := lift T L D C cal ha
  obtain ⟨y,hy,ey⟩ := lift T L D C cal hb
  obtain ⟨z,hz,ez⟩ := lift T L D C cal hc
  have eq : y = z := certain T L D face (homog C e) he hx
    ((homog_unit C e ex).trans ea)
    ⟨hy,(homog_unit C e ey).trans eb⟩ ⟨hz,(homog_unit C e ez).trans ec⟩
  rw [eq,ez] at ey
  exact congrArg Prod.snd ey.symm

end
end FromAxioms.SingleLevel
