import math.FiniteChannels
import math.QuantumTheory

namespace Theory
noncomputable section
open Matrix Set StateCount ModelOperations QuantumTheory
open StateAutomorphisms QuantumChannels Composite Universal
open scoped Kronecker ComplexOrder

namespace FiniteChannels
variable {V W U : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup U] [Module ℝ U]
    {n m : Type} [Fintype n] [Fintype m]
    {P : Operations V} {Q : Operations W} {R : Operations U}
    {C : V →ₗ[ℝ] Matrix n n ℂ} {D : W →ₗ[ℝ] Matrix m m ℂ}
    {J : U →ₗ[ℝ] Matrix (n × n) (n × n) ℂ}

variable [DecidableEq n] [DecidableEq m]

/-- Transport a preparation process through the two actual state bijections.
A single copy of the input suffices as the reference. -/
theorem analyze (convex : Convex ℝ P.states) (input : BijOn C P.states (densities n))
    (output : BijOn D Q.states (densities m))
    (joint : BijOn J R.states (densities (n × n))) {f : V → W} (hf : Process P Q f) :
    ∃ Φ, Analysis P R C D J f Φ := by
  let g := fun X => D (f (Function.invFunOn C P.states X))
  have read (x) (hx : x ∈ P.states) : g (C x) = D (f x) := by
    unfold g
    rw [input.invOn_invFunOn.1 hx]
  have mix : StateExtension.Mixtures g := by
    constructor
    · intro X hX
      obtain ⟨x,hx,rfl⟩ := input.surjOn hX
      rw [read x hx]
      exact output.mapsTo (hf.valid hx)
    · intro X Y hX hY a b ha hb hab
      obtain ⟨x,hx,rfl⟩ := input.surjOn hX
      obtain ⟨y,hy,rfl⟩ := input.surjOn hY
      rw [read x hx,read y hy,← map_smul,← map_smul,← map_add,
        read _ (convex hx hy ha hb hab),hf.mix x hx y hy a b ha hb hab,map_add,map_smul,map_smul]
  obtain ⟨Φ,⟨agree,tp,pos⟩,_⟩ := StateExtension.extension mix
  have test : Passes R J Φ ↔ Choi.CP Φ := by
    rw [← StateExtension.idle_iff]
    constructor
    · intro h X hX
      obtain ⟨z,hz,rfl⟩ := joint.surjOn hX
      exact h z hz
    · exact fun h z hz => h _ (joint.mapsTo hz)
  refine ⟨Φ,fun x hx => (agree _ (input.mapsTo hx)).trans (read x hx),?_,tp,pos,
    ⟨fun h => ⟨test.mp h,tp⟩,fun h => test.mpr h.cp⟩,test.trans Choi.choi,
    fun h => realizations ⟨test.mp h,tp⟩⟩
  intro Ψ hΨ
  have eq (X) (hX : StateExtension.Density X) : Ψ X = g X := by
    obtain ⟨x,hx,rfl⟩ := input.surjOn hX
    exact (hΨ _ hx).trans (read _ hx).symm
  apply LinearMap.ext
  intro X
  obtain ⟨_,A,B,_,_,ha,hb,rfl,_⟩ := StateExtension.ExtendsAt.total g X
  rw [map_add,map_smul,ha.agree eq,hb.agree eq,map_add,map_smul,ha.agree agree,hb.agree agree]

variable (convex : Convex ℝ P.states) (pairs : Convex ℝ R.states)
    (input : BijOn C P.states (densities n))
    (joint : BijOn J R.states (densities (n × n)))
include convex pairs input joint

/-- Transfer an arbitrary output specification in both directions.
This characterizes state transformations, without asserting that an
irreversible channel belongs to the reversible group of devices. -/
theorem outputs (spec : V → Matrix (n × n) (n × n) ℂ → Prop) :
    (∃ f, Admissible P R C J f ∧ ∀ x ∈ P.states, spec x (J (f x))) ↔
    ∃ Φ : Choi.Map n (n × n), IsChannel Φ ∧ ∀ x ∈ P.states, spec x (Φ (C x)) := by
  constructor
  · rintro ⟨f,⟨hf,Φ,agree,ok⟩,h⟩
    obtain ⟨Ψ,hΨ⟩ := analyze convex input joint joint hf
    have chan : IsChannel Φ := by
      rw [hΨ.unique Φ agree] at ok ⊢
      exact hΨ.criterion.mp ok
    exact ⟨Φ,chan,fun x hx => by rw [agree _ hx]; exact h x hx⟩
  rintro ⟨Φ,hΦ,h⟩
  let f (x) := Function.invFunOn J R.states (Φ (C x))
  have read (x) (hx : x ∈ P.states) : f x ∈ R.states ∧ J (f x) = Φ (C x) := by
    have hX := input.mapsTo hx
    have hy : Φ (C x) ∈ densities (n × n) := by
      obtain ⟨K,_,hk⟩ := hΦ.kraus
      exact ⟨by rw [hk]; exact evolve_pos _ hX.1,(hΦ.tp _).trans hX.2⟩
    obtain ⟨z,hz,eq⟩ := joint.surjOn hy
    have e : f x = z := by unfold f; rw [← eq,joint.invOn_invFunOn.1 hz]
    rw [e]
    exact ⟨hz,eq⟩
  refine ⟨f,⟨⟨fun x hx => (read x hx).1,?_⟩,Φ,fun x hx => (read x hx).2.symm,
    fun z hz => hΦ.cp _ _ (joint.mapsTo hz).1⟩,?_⟩
  · intro x hx y hy a b ha hb hab
    have hm := convex hx hy ha hb hab
    apply joint.injOn (read _ hm).1 (pairs (read _ hx).1 (read _ hy).1 ha hb hab)
    rw [(read _ hm).2,map_add C,map_smul C,map_smul C,map_add J,map_smul J,map_smul J,
      (read _ hx).2,(read _ hy).2]
    simp only [← Complex.coe_smul,map_add,map_smul]
  · intro x hx
    rw [(read x hx).2]
    exact h x hx

/-- Reproduce each input in both marginals of a single allowed state
map precisely for commuting preparations. -/
theorem broadcasting {ι : Type} [Fintype ι] (x : ι → V) (hx : ∀ i, x i ∈ P.states) :
    (∃ f, Admissible P R C J f ∧ ∀ i,
      ptraceB (J (f (x i))) = C (x i) ∧ ptraceA (J (f (x i))) = C (x i)) ↔
    ∀ i j, Commute (C (x i)) (C (x j)) := by
  let spec := fun v X => ∀ i, v = x i → ptraceB X = C v ∧ ptraceA X = C v
  have out := outputs convex pairs input joint spec
  have bcast := Broadcast.no_broadcasting (fun i => C (x i)) (fun i => (input.mapsTo (hx i)).1)
  refine Iff.trans ?_ bcast
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨Φ,hΦ,hc⟩ := out.mp ⟨f,hf,fun v _ i e => by rw [e]; exact h i⟩
    exact ⟨Φ,hΦ,fun i => hc _ (hx i) i rfl⟩
  · rintro ⟨Φ,hΦ,h⟩
    obtain ⟨f,hf,hc⟩ := out.mpr ⟨Φ,hΦ,fun v _ i e => by rw [e]; exact h i⟩
    exact ⟨f,hf,fun i => hc _ (hx i) i rfl⟩

omit pairs joint in
theorem pure {x : V} (hx : x ∈ P.states.extremePoints ℝ) :
    ∃ v : n → ℂ, star v ⬝ᵥ v = 1 ∧ C x = ketbra v v := by
  suffices C x ∈ (densities n).extremePoints ℝ by rwa [extremePoints_densities] at this
  refine mem_extremePoints.mpr ⟨input.mapsTo hx.1,?_⟩
  intro X hX Y hY h
  obtain ⟨u,hu,rfl⟩ := input.surjOn hX
  obtain ⟨v,hv,rfl⟩ := input.surjOn hY
  obtain ⟨a,b,ha,hb,hab,eq⟩ := h
  have he := input.injOn (convex hu hv ha.le hb.le hab) hx.1
    (by rw [map_add,map_smul,map_smul,eq])
  obtain ⟨l,r⟩ := (mem_extremePoints.mp hx).2 u hu v hv ⟨a,b,ha,hb,hab,he⟩
  exact ⟨congrArg C l,congrArg C r⟩

/-- Purity and distinctness are properties of the original preparations.
The output here is the full tensor square of the preparation. -/
theorem cloning {ι : Type} [Fintype ι] (x : ι → V)
    (hx : ∀ i, x i ∈ P.states.extremePoints ℝ) :
    (∃ f, Admissible P R C J f ∧ ∀ i, J (f (x i)) = C (x i) ⊗ₖ C (x i)) ↔
      ∀ i j, x i ≠ x j → C (x i) * C (x j) = 0 := by
  choose v hv eq using fun i => pure convex input (hx i)
  have out := outputs convex pairs input joint
    (fun u X => ∀ i, u = x i → X = C u ⊗ₖ C u)
  have criterion := Broadcast.no_cloning v hv
  constructor
  · rintro ⟨f,hf,h⟩ i j ne
    obtain ⟨Φ,hΦ,copy⟩ := out.mp ⟨f,hf,fun u _ i e => by rw [e]; exact h i⟩
    have diff : ketbra (v i) (v i) ≠ ketbra (v j) (v j) := by
      rw [← eq,← eq]
      exact fun he => ne (input.injOn (hx i).1 (hx j).1 he)
    have zero := criterion.mp ⟨Φ,hΦ,fun k => by rw [← eq]; exact copy _ (hx k).1 k rfl⟩ i j diff
    rw [eq,eq,ketbra_mul_ketbra,zero,zero_smul]
  · intro h
    have perp (i j) (ne : ketbra (v i) (v i) ≠ ketbra (v j) (v j)) :
        star (v i) ⬝ᵥ v j = 0 := by
      have diff : x i ≠ x j := by rw [← eq,← eq] at ne; exact ne ∘ congrArg C
      apply (Broadcast.pure_commute (hv i) (hv j) ne).mp
      change _ * _ = _ * _
      rw [← eq,← eq,h i j diff,h j i diff.symm]
    obtain ⟨Φ,hΦ,copy⟩ := criterion.mpr perp
    obtain ⟨f,hf,hc⟩ := out.mpr ⟨Φ,hΦ,fun u _ i e => by rw [e,eq]; exact copy i⟩
    exact ⟨f,hf,fun i => hc _ (hx i).1 i rfl⟩
end FiniteChannels

namespace FiniteData
open FiniteChannels

variable {F : ℕ → System.{0}} (O : Family F)

/-- For each input and output size, use one pair of laboratory charts
for every process. No extension or channel is assumed. -/
theorem finite_channels (N M : ℕ)
    (source : Reconstructed O N) (target : Reconstructed O M)
    (reference : Reconstructed O (N*N)) (convex : Convex ℝ (O N).states) :
    ∃ (C : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)
      (D : (F M).Space →ₗ[ℝ] Matrix (Fin M) (Fin M) ℂ)
      (J : (F (N*N)).Space →ₗ[ℝ] Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      Identifies (O N) C ∧ Identifies (O M) D ∧
      BijOn J (O (N*N)).states (densities (Fin N × Fin N)) ∧
      ∀ f, Process (O N) (O M) f → ∃ Φ, Analysis (O N) (O (N*N)) C D J f Φ := by
  obtain ⟨C,hC⟩ := source
  obtain ⟨D,hD⟩ := target
  obtain ⟨L,hL⟩ := reference
  obtain ⟨J,hJ,_⟩ := encoded hL (finProdFinEquiv (m := N) (n := N))
  exact ⟨C,D,J,hC,hD,hJ,fun _ => analyze convex hC.states hD.states hJ⟩

/-- The same encoded pair and the same input chart work for every
finite list. Purity means extremality before reconstruction. -/
theorem finite_broadcasting (N : ℕ)
    (source : Reconstructed O N) (reference : Reconstructed O (N*N))
    (convex : Convex ℝ (O N).states) (pairs : Convex ℝ (O (N*N)).states) :
    ∃ (C : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)
      (J : (F (N*N)).Space →ₗ[ℝ] Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      Identifies (O N) C ∧ BijOn J (O (N*N)).states (densities (Fin N × Fin N)) ∧
      ∀ (ι : Type) [Fintype ι] (x : ι → (F N).Space),
      ((∀ i, x i ∈ (O N).states) →
        ((∃ f, Admissible (O N) (O (N*N)) C J f ∧ ∀ i,
          ptraceB (J (f (x i))) = C (x i) ∧ ptraceA (J (f (x i))) = C (x i)) ↔
          ∀ i j, Commute (C (x i)) (C (x j)))) ∧
      ((∀ i, x i ∈ (O N).states.extremePoints ℝ) →
        ((∃ f, Admissible (O N) (O (N*N)) C J f ∧ ∀ i, J (f (x i)) = C (x i) ⊗ₖ C (x i)) ↔
          ∀ i j, x i ≠ x j → C (x i) * C (x j) = 0)) := by
  obtain ⟨C,hC⟩ := source
  obtain ⟨L,hL⟩ := reference
  obtain ⟨J,hJ,_⟩ := encoded hL (finProdFinEquiv (m := N) (n := N))
  exact ⟨C,J,hC,hJ,fun _ _ x => ⟨broadcasting convex pairs hC.states hJ x,cloning convex pairs hC.states hJ x⟩⟩
end FiniteData
end
end Theory
