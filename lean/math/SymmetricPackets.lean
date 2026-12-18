import math.SchrodingerDomain

/-!
# Symmetric momentum wavefunctions in all particle numbers
-/
namespace Theory.SymmetricPackets
noncomputable section
open MeasureTheory Set Filter Topology SchrodingerMath
open scoped ENNReal InnerProductSpace

/-- A particle label may include discrete components such as helicity.
A configuration records multiplicity and forgets the order of particles. -/
@[ext] structure Configuration (X : Type*) where
  labels : Multiset X

variable {X : Type*}

/-- The coordinate map from ordered labels onto the symmetric sector. -/
def pack (n : ℕ) (x : Fin n → X) : Configuration X :=
  ⟨Finset.univ.val.map x⟩

def number (z : Configuration X) := z.labels.card

theorem particles (n : ℕ) (x : Fin n → X) : number (pack n x) = n := by
  simp [number,pack]

theorem pack_sum (n) (x : Fin n → X) :
    (pack n x).labels = ∑ i, ({x i} : Multiset X) := by
  have e := Multiset.sum_map_singleton (Finset.univ.val.map x)
  rw [Multiset.map_map] at e
  exact e.symm

theorem exchange (n) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    pack n (x ∘ σ) = pack n x := by
  ext1
  rw [pack_sum,pack_sum]
  exact Equiv.sum_comp σ (fun i => ({x i} : Multiset X))

theorem enumerate (z : Configuration X) : ∃ n x, pack n x = z := by
  rcases z with ⟨s⟩
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0,Fin.elim0,?_⟩
    ext1
    simp [pack_sum]
  | cons a s ih =>
    obtain ⟨n,x,h⟩ := ih
    have e : (pack n x).labels = s := congrArg Configuration.labels h
    refine ⟨n+1,Fin.cons a x,?_⟩
    ext1
    rw [pack_sum,Fin.sum_univ_succ]
    simp [← pack_sum,e]

theorem pack_eq_iff {n} {x y : Fin n → X} :
    pack n x = pack n y ↔ ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  classical
  refine ⟨fun h => ?_,?_⟩
  · have size (v : Fin n → X) (a) :
        Fintype.card {i // v i = a} = (pack n v).labels.count a := by
      rw [Fintype.card_subtype,pack,Multiset.count_map]
      simp_rw [@eq_comm _ a]
      rfl
    let f (a : X) : {i // y i = a} ≃ {i // x i = a} :=
      Fintype.equivOfCardEq (by rw [size,size,h])
    let σ := (Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv x))
    exact ⟨σ,funext fun i => (f (y i) ⟨i,rfl⟩).property.symm⟩
  rintro ⟨σ,rfl⟩
  exact (exchange n x σ).symm



def total (e : X → ℝ) (z : Configuration X) : ℝ := (z.labels.map e).sum

theorem total_pack (e : X → ℝ) (n) (x : Fin n → X) :
    total e (pack n x) = ∑ i, e (x i) := by
  unfold total pack
  rw [Multiset.map_map]
  rfl

variable [MeasurableSpace X]

/-- The quotient σ-algebra, sector by sector. -/
instance : MeasurableSpace (Configuration X) :=
  ⨅ n : ℕ, MeasurableSpace.map (pack (X:=X) n) inferInstance

theorem measurable_pack (n : ℕ) : Measurable (pack (X:=X) n) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs n

theorem measurable_iff {Y : Type*} [MeasurableSpace Y] {f : Configuration X → Y} :
    Measurable f ↔ ∀ n, Measurable (fun x => f (pack n x)) := by
  refine ⟨fun h n => h.comp (measurable_pack _),fun h s hs => ?_⟩
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => h n hs

theorem measurable_number : Measurable (number (X:=X)) := by
  rw [measurable_iff]
  intro n
  simp_rw [particles]
  exact measurable_const

theorem measurable_total {e : X → ℝ} (h : Measurable e) : Measurable (total e) := by
  rw [measurable_iff]
  intro n
  simp_rw [total_pack]
  exact Finset.measurable_sum _ fun i _ => h.comp (measurable_pi_apply i)

/-- Every measurable family of symmetric wavefunctions has a unique
representative on the space of finite configurations. -/
theorem descend {Y : Type*} [MeasurableSpace Y] (f : ∀ n : ℕ, (Fin n → X) → Y)
    (hf : ∀ n, Measurable (f n))
    (hs : ∀ n x (σ : Equiv.Perm (Fin n)), f n (x ∘ σ) = f n x) :
    ∃! g : Configuration X → Y, Measurable g ∧ ∀ n x, g (pack n x) = f n x := by
  choose k u hu using enumerate (X:=X)
  let g (z) := f (k z) (u z)
  have h (n) x : g (pack n x) = f n x := by
    have unique {i j : ℕ} {v : Fin i → X} {w : Fin j → X}
        (e : pack i v = pack j w) : f i v = f j w := by
      have ij : i = j := by rw [← particles _ v,e,particles]
      subst j
      obtain ⟨σ,rfl⟩ := pack_eq_iff.mp e
      exact (hs _ _ _).symm
    exact unique (hu _)
  refine ⟨g,⟨measurable_iff.mpr (fun n => ?_),h⟩,fun a ha => ?_⟩
  · simpa only [h] using hf n
  funext z
  obtain ⟨n,x,rfl⟩ := enumerate z
  rw [ha.2,h]



variable (μ : Measure X)

def sector (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ => μ

def space : Measure (Configuration X) :=
  Measure.sum fun n : ℕ => (sector μ n).map (pack n)

abbrev Fock := Lp ℂ 2 (space μ)

theorem lift_ae {P : Configuration X → Prop} (h : ∀ᵐ z ∂space μ, P z) (n : ℕ) :
    ∀ᵐ x ∂sector μ n, P (pack n x) :=
  ae_of_ae_map (measurable_pack _).aemeasurable (Measure.ae_sum_iff.mp h n)

/-- The sum of the symmetric sector integrals has no extra factorial. -/
theorem sum_sectors {f : Configuration X → ℝ≥0∞} (h : Measurable f) :
    ∫⁻ z, f z ∂space μ = ∑' n : ℕ, ∫⁻ x, f (pack n x) ∂sector μ n := by
  rw [space,lintegral_sum_measure]
  exact tsum_congr fun n => lintegral_map h (measurable_pack n)

theorem square_sum {f : Configuration X → ℂ} (h : Measurable f) :
    MemLp f 2 (space μ) ↔
      (∑' n : ℕ, ∫⁻ x, ‖f (pack n x)‖ₑ ^ 2 ∂sector μ n) < ∞ := by
  rw [MemLp,and_iff_right h.aestronglyMeasurable,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two]
  rw [sum_sectors μ (h.enorm.pow_const (2 : ℕ))]

def empty (X : Type*) : Set (Configuration X) := {z | number z = 0}

theorem measurable_empty : MeasurableSet (empty X) :=
  measurable_number (measurableSet_singleton 0)

theorem volume_empty : space μ (empty X) = 1 := by
  rw [space,Measure.sum_apply _ measurable_empty,tsum_eq_single 0]
  · rw [Measure.map_apply (measurable_pack _) measurable_empty]
    have e : (pack 0) ⁻¹' empty X = univ := by ext; simp [empty,particles]
    rw [e,sector,Measure.pi_of_empty _ Fin.elim0,measure_univ]
  intro n hn
  rw [Measure.map_apply (measurable_pack _) measurable_empty]
  have e : (pack n) ⁻¹' empty X = ∅ := by ext; simp [empty,particles,hn]
  rw [e,measure_empty]

def vacuum : Fock μ :=
  indicatorConstLp 2 measurable_empty (by rw [volume_empty]; simp) (1 : ℂ)

theorem norm_vacuum : ‖vacuum μ‖ = 1 := by
  rw [vacuum,norm_indicatorConstLp (by norm_num) (by norm_num),measureReal_def,volume_empty]
  simp


end
end Theory.SymmetricPackets
