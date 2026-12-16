import FromAxioms.KineticFrame
import FromAxioms.AxiomExperiments

/-!
# From S1 on continuous Lorentz frames to the massive-mode equation

An explicit family of reversible boosts takes a rest momentum to each
momentum used in the quadratic symbol test. The path starts at the
identity and preserves the spacetime interval at every parameter.
The second-order assumption and rest normalization remain explicit.
-/
namespace FromAxioms.ObserverAction
open KineticFrame
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

abbrev Event (X : Type*) := ℝ × X
def interval (p : Event X) := p.1^2 - ‖p.2‖^2

def inertial (L : Module.End ℝ (Event X)) :=
  ∃ path : ℝ → Module.End ℝ (Event X),
    (∀ p, Continuous fun t => path t p) ∧ path 0 = LinearMap.id ∧ path 1 = L ∧
    ∀ t, Function.Bijective (path t) ∧ ∀ p, interval (path t p) = interval p

def boost (v : X) (g a : ℝ) : Module.End ℝ (Event X) where
  toFun p := (g*p.1 + a*inner ℝ v p.2, p.2 + (a*p.1 + (g-1)*inner ℝ v p.2) • v)
  map_add' := by
    intro p q
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,inner_add_right]
      ring
    · simp only [Prod.fst_add,Prod.snd_add,inner_add_right]
      module
  map_smul' := by
    intro r p
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,RingHom.id_apply,smul_eq_mul]
      ring
    · simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,RingHom.id_apply,smul_eq_mul]
      module

theorem preserves {v : X} (hv : ‖v‖ = 1) {g a : ℝ} (h : g^2 - a^2 = 1) (p : Event X) :
    interval (boost v g a p) = interval p := by
  simp only [interval,boost,LinearMap.coe_mk,AddHom.coe_mk,norm_add_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs]
  rw [real_inner_comm v p.2]
  linear_combination (p.1^2 - (inner ℝ v p.2)^2) * h

theorem reverse {v : X} (hv : ‖v‖ = 1) {g a : ℝ} (h : g^2 - a^2 = 1) :
    Function.LeftInverse (boost v g (-a)) (boost v g a) := by
  intro p
  apply Prod.ext
  · simp only [boost,LinearMap.coe_mk,AddHom.coe_mk,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
    linear_combination p.1 * h
  · simp only [boost,LinearMap.coe_mk,AddHom.coe_mk,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
    rw [add_assoc,← add_smul]
    have eq : a*p.1 + (g-1)*inner ℝ v p.2 +
        (-a*(g*p.1 + a*inner ℝ v p.2) + (g-1)*(inner ℝ v p.2 +
          (a*p.1 + (g-1)*inner ℝ v p.2))) = 0 := by
      linear_combination (inner ℝ v p.2) * h
    rw [eq,zero_smul,add_zero]

theorem frame {v : X} (hv : ‖v‖ = 1) : inertial (boost v (5/3) (4/3)) := by
  let a : ℝ → ℝ := fun t => 4*t/3
  let g : ℝ → ℝ := fun t => Real.sqrt (1+(a t)^2)
  have he : g 1 = 5/3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr
    norm_num [a]
  refine ⟨fun t => boost v (g t) (a t),fun p => ?_,?_,?_,fun t => ?_⟩
  · simp only [boost,LinearMap.coe_mk,AddHom.coe_mk,g,a]
    fun_prop
  · ext p <;> simp [boost,g,a]
  · norm_num [he,a]
  · have h : (g t)^2 - (a t)^2 = 1 := by
      unfold g
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hl := reverse hv h
    have hr := reverse hv (show (g t)^2 - (-(a t))^2 = 1 by rw [neg_sq,h])
    rw [neg_neg] at hr
    exact ⟨⟨hl.injective,hr.surjective⟩,preserves hv h⟩

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (K : Form X Y)

/-- S1 for a scalar symbol or internal components on which the
spacetime frame does not act. -/
def relativity := ∀ L, inertial L → ∀ p : Event X,
  symbol K (L p).1 (L p).2 = symbol K p.1 p.2

theorem recover (s1 : relativity K) : agrees K := by
  intro p
  by_cases hp : p = 0
  · simp [hp]
  let v := ‖p‖⁻¹ • p
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,hp]
  have e : boost v (5/3) (4/3) (3*‖p‖,0) = (5*‖p‖,(4:ℝ) • p) := by
    simp only [boost,LinearMap.coe_mk,AddHom.coe_mk,inner_zero_right,mul_zero,add_zero,
      zero_add,v,smul_smul]
    have hn := norm_ne_zero_iff.mpr hp
    apply Prod.ext
    · dsimp; ring
    · dsimp
      congr 1
      field_simp
  have h := s1 _ (frame hv) (3*‖p‖,0)
  rw [e] at h
  exact h

theorem iff_normal : relativity K ↔
    ∀ t p, symbol K t p = (t^2 - ‖p‖^2) • K.time := by
  refine ⟨fun h => forced K (recover K h),?_⟩
  rintro h L ⟨path,_,_,rfl,hp⟩ p
  rw [h,h]
  exact congrArg (fun t : ℝ => t • K.time) ((hp 1).2 p)

section Action
open FiniteGap MassiveExpansion ActionBasis ActionSeries
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  (G : Gap E) (R : Sources ι E)

/-- The Fourier equation uses the tested symbol, at any momentum
whose invariant matches the chosen expansion scale. -/
def equation (K : Form X (Module.End ℝ E)) (p : Event X) (y : ι → E) :=
  ∀ i, G.D (y i) = R.source i + symbol K p.1 p.2 (y i)

omit [Fintype ι] in
theorem identify (K : Form X (Module.End ℝ E)) (hn : K.time = LinearMap.id)
    (s1 : relativity K) (p : Event X) (z : ℝ) (hz : interval p = z * (G.d/2)) (y : ι → E) :
    equation G R K p y ↔ ∀ i, G.solves (R.source i) z (y i) := by
  unfold interval at hz
  simp only [equation,(iff_normal K).mp s1,hn,hz,LinearMap.smul_apply,
    LinearMap.id_apply,Gap.solves]

omit [InnerProductSpace ℝ X] in
theorem momentum (z : ℝ) (hz : 0 ≤ z) : ∃ p : Event X, interval p = z * (G.d/2) := by
  have hp := G.positive
  refine ⟨(Real.sqrt (z * (G.d/2)),0),?_⟩
  simp [interval,Real.sq_sqrt (show 0 ≤ z * (G.d/2) by positivity)]

variable [G.Regular]

def prediction (K : Form X (Module.End ℝ E)) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
    (∃ p : Event X, interval p = (t*s)^2 * (G.d/2)) ∧
    ∀ p, interval p = (t*s)^2 * (G.d/2) →
      (∃! y, equation G R K p y) ∧
      ∀ y, equation G R K p y →
        ‖observable R t s y - five (retained (action G R)) (scaled t s (fun _ z => z))‖ ≤
          (t^5 + s^3) * ∑' w, ‖action G R w‖

theorem transfer (h : law G R) (K : Form X (Module.End ℝ E))
    (hn : K.time = LinearMap.id) (s1 : relativity K) : prediction G R K := by
  intro t ht s hs
  refine ⟨momentum G _ (sq_nonneg _),fun p hp => ?_⟩
  simp_rw [identify G R K hn s1 p _ hp]
  exact h.2 t ht s hs

end Action

open LabInterference AxiomExperiments VacuumCurvature FiniteGap
  QubitFromModel QuantumConsequences QuantumTheory MassiveExpansion
  ProbeModels TransitionMeter

/-- MapID leading-gravity-matter-action. The same binary effect
certifies the canonical charge experiments. Given the local source
vertices, use S1 for the Fourier symbol and S3 for the mass operator. -/
theorem leading_gravity_matter_action
    {F : ℕ → StateCount.System} {W G H : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (W →L[ℝ] W)}
    {S : Set W} {M : Model ρ S F H} {ops : Family F} (r : Rules M ops)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (smooth : ContDiff ℝ 2 V) (s3 : vacuum V)
    {ι : Type} [Fintype ι] (R : Sources ι (Massive (mass V)))
    (ok : ∀ i, allowed (2/3) (-1) (R.vertex i))
    (K : Form X (Module.End ℝ (Massive (mass V)))) (hn : K.time = LinearMap.id)
    (s1 : relativity K) :
    ∃ (D : Port (ops 2)) (d : Meter (ops 2)) (hv : Stable (mass V)), d.test = D.yes ∧
      chargeLaw d ∧ Response (mass V) hv ∧
      prediction (FiniteGap.sector (mass V) hv) R K := by
  obtain ⟨D,d,he,_,charge,act⟩ := (AxiomExperiments.from_rules r).1
  obtain ⟨hv,response,_,law⟩ := act _ V smooth s3
  exact ⟨D,d,hv,he,charge,response,transfer _ R
    (law _ R 1 one_pos _ _ (charge.1 1) ok) K hn s1⟩

end
end FromAxioms.ObserverAction
