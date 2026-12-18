import math.HorizonModes
import math.GaussianReadings
import math.CyclicFlow
import math.WeylVacuum

/-!
# A regular Gaussian state and its exterior Killing-time KMS law

Positive measurements indexed by the packet resolution determine the
global correlation. Field equation pulses become the identity in the
Weyl representation. The half-turn test is used only for exterior
packets. Cyclicity of the exterior subalgebra is not required.
-/
namespace Theory
noncomputable section
open Filter Topology GaussianReadings ModularStrip
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {F R : Type*} [AddCommGroup F] [Module ℝ F]

namespace KillingReadings

structure Lab (F R : Type*) [AddCommGroup F] where
  level : ℕ → F →+ F →+ ℂ
  equation : R → F
  outside : AddSubgroup F
  shift : ℝ → F →+ F

variable (D : Lab F R)
def entry (f g : F) := limUnder atTop (fun n => D.level n f g)

/-- An additive time action preserving the exterior subgroup. -/
structure Shifts (D : Lab F R) : Prop where
  origin : ∀ f, D.shift 0 f = f
  successive : ∀ t s f, D.shift (t+s) f = D.shift t (D.shift s f)
  exterior : ∀ t, ∀ f ∈ D.outside, D.shift t f ∈ D.outside

/-- The properties of the limiting kernel needed by the Weyl construction.
The spectral expansion and the data at individual resolutions can be
forgotten once these conditions have been proved. -/
structure Kernel (D : Lab F R) : Prop extends Shifts D where
  limit : ∀ f g, Tendsto (fun n => D.level n f g) atTop (𝓝 (entry D f g))
  positive : (Matrix.of fun f g => entry D f g).PosSemidef
  real : ∀ (r : ℝ) f g, entry D (r • f) g = r • entry D f g
  free : ∀ r f, entry D (D.equation r) f = 0
  stationary : ∀ t f g, entry D (D.shift t f) (D.shift t g) = entry D f g
  continuous : ∀ f g, Continuous (fun t => entry D f (D.shift t g))
  boundary : ∀ f g : D.outside, Boundary (fun t => entry D f (D.shift t g))
    (fun t => conj (entry D f (D.shift t g)))

/-- Local uniform convergence along the orbit already gives convergence
at time zero. The sequence needs no separate Cauchy hypothesis. -/
theorem limit_of_shifts {D : Lab F R} (origin : ∀ f, D.shift 0 f = f)
    (f g : F) (hc : ∀ n, Continuous (fun t => D.level n f (D.shift t g)))
    (hu : TendstoLocallyUniformly (fun n t => D.level n f (D.shift t g))
      (fun t => entry D f (D.shift t g)) atTop) :
    Tendsto (fun n => D.level n f g) atTop (𝓝 (entry D f g)) := by
  have h := hu.continuous (Frequently.of_forall hc)
  simpa only [origin] using hu.tendsto_comp h.continuousAt (tendsto_const_nhds (x := (0:ℝ)))

variable {D} (test : Kernel D)

include test in
theorem converges (f g : F) : Tendsto (fun n => D.level n f g) atTop (𝓝 (entry D f g)) :=
  test.limit f g

def covariance (test : Kernel D) : F →+ F →+ ℂ where
  toFun f := {
    toFun := entry D f
    map_zero' := tendsto_nhds_unique (converges test f 0) (by simp)
    map_add' g h := tendsto_nhds_unique (converges test f (g+h))
      (by simpa only [map_add] using (converges test f g).add (converges test f h)) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro f
    exact tendsto_nhds_unique (converges test 0 f) (by simp)
  map_add' f g := by
    apply AddMonoidHom.ext
    intro h
    exact tendsto_nhds_unique (converges test (f+g) h) (by
      simp only [map_add,AddMonoidHom.add_apply]
      exact (converges test f h).add (converges test g h))

theorem positive : (Matrix.of fun f g => (covariance test) f g).PosSemidef :=
  test.positive

theorem stationary (t : ℝ) (f g : F) : (covariance test) (D.shift t f) (D.shift t g) = (covariance test) f g :=
  test.stationary t f g

theorem equation (r : R) (f : F) : (covariance test) (D.equation r) f = 0 :=
  test.free r f

theorem rescale (r : ℝ) (f g : F) : (covariance test) (r • f) g = r • (covariance test) f g :=
  test.real r f g

theorem continuous (f g : F) : Continuous (fun t => (covariance test) f (D.shift t g)) :=
  test.continuous f g

theorem hermitian (f g : F) : (covariance test) g f = conj ((covariance test) f g) :=
  symmetry (covariance test) (positive test) f g

variable (V : GaussianReadings.State (covariance test))

def vector (f : F) : V.E := V.W f V.Ω

theorem gram (f g : F) : ⟪vector test V f,vector test V g⟫_ℂ =
    WeylConstruction.kernel (covariance test) f g := by
  unfold vector
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    V.adj,← mul_apply_eq_comp,V.law,smul_apply,inner_smul_right,V.gaussian,
    ← WeylConstruction.phase_eq (covariance test) (hermitian test),WeylConstruction.phase,WeylConstruction.kernel]
  simp only [map_add,map_neg,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,← Complex.exp_add]
  congr 1
  ring

theorem normalized : ⟪V.Ω,V.Ω⟫_ℂ = 1 := by
  simpa [V.unit] using V.gaussian 0

/-- The normalized overlap cancels both one-packet factors. It is
measured in the Weyl state, with no separate two-point function. -/
def fringe (f g : F) : ℂ :=
  ⟪vector test V f, vector test V g⟫_ℂ /
    (⟪vector test V f, vector test V 0⟫_ℂ * ⟪vector test V 0, vector test V g⟫_ℂ)

theorem fringe_eq (f g : F) : fringe test V f g = Complex.exp ((covariance test) f g) := by
  simp only [fringe,gram,WeylConstruction.kernel,map_zero,AddMonoidHom.zero_apply,
    ← Complex.exp_add,← Complex.exp_sub]
  congr 1
  ring

def twoPoint (f g : F) : ℂ := deriv (fun t : ℝ => fringe test V (t • f) g) 0

theorem twoPoint_eq (f g : F) : twoPoint test V f g = entry D f g := by
  have d : HasDerivAt (fun t : ℝ => fringe test V (t • f) g) ((covariance test) f g) 0 := by
    simp only [fringe_eq,rescale,Complex.real_smul]
    simpa using! ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const ((covariance test) f g)).cexp
  exact d.deriv

theorem free (r : R) : V.W (D.equation r) = 1 := by
  apply WeylConstruction.determine (vector test V) V.total
  intro f
  apply sub_eq_zero.mp
  apply V.total
  intro g
  change ⟪vector test V g,V.W (D.equation r) (V.W f V.Ω) - V.W f V.Ω⟫_ℂ = 0
  rw [inner_sub_right,← mul_apply_eq_comp,V.law,equation]
  simp only [Complex.zero_im,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,smul_apply]
  change ⟪vector test V g,vector test V (D.equation r + f)⟫_ℂ -
    ⟪vector test V g,vector test V f⟫_ℂ = 0
  have h (u : F) : (covariance test) u (D.equation r) = 0 := by rw [hermitian,equation,map_zero]
  simp only [gram,WeylConstruction.kernel,map_add,AddMonoidHom.add_apply,equation,h,
    add_zero,zero_add,sub_self]

theorem regular (f : F) : Continuous (fun t : ℝ => ⟪V.Ω,V.W (t • f) V.Ω⟫_ℂ) := by
  have h (t : ℝ) : (covariance test) (t • f) (t • f) = t • conj (t • (covariance test) f f) := by
    rw [rescale,hermitian test (t • f) f,rescale]
  simp_rw [V.gaussian,h]
  fun_prop

theorem implementation :
    ∃ U : Stone.Flow V.E, ∀ (t : ℝ) (f : F), U.U t (vector test V f) = vector test V (D.shift t f) := by
  apply CyclicFlow.implement (fun t => D.shift t) test.origin test.successive V.total
  · intro t f g
    change ⟪vector test V _,vector test V _⟫_ℂ = ⟪vector test V f,vector test V g⟫_ℂ
    simp only [gram,WeylConstruction.kernel,stationary]
  intro f g
  change Continuous (fun t => ⟪vector test V f,vector test V (D.shift t g)⟫_ℂ)
  simp only [gram,WeylConstruction.kernel,stationary]
  exact (continuous_const.add (continuous test f g)).cexp

def flow : Stone.Flow V.E := Classical.choose (implementation test V)

theorem vector_shift (t : ℝ) (f : F) :
    (flow test V).U t (vector test V f) = vector test V (D.shift t f) :=
  Classical.choose_spec (implementation test V) t f

theorem fixed (t : ℝ) : (flow test V).U t V.Ω = V.Ω := by
  simpa [vector,V.unit] using vector_shift test V t 0

def external (f : D.outside) : V.E →L[ℂ] V.E := V.W f

theorem family : DoubleCommutant.Family (external test V) :=
  ⟨⟨0,V.unit⟩,fun f => ⟨-f,V.adj f⟩,fun f g => ⟨_,f+g,V.law f g⟩⟩

def algebra : VonNeumannAlgebra V.E := VacuumAlgebra.algebra (family test V)

theorem generators (f g : D.outside) :
    ModularGraph.KMS (flow test V) (VacuumAlgebra.pair V.Ω (external test V f))
      (VacuumAlgebra.pair V.Ω (external test V g)) := by
  obtain ⟨Z,h,l,r⟩ := test.boundary f g
  simp only [ModularGraph.KMS,VacuumAlgebra.pair,external,V.adj]
  change Boundary (fun t => ⟪vector test V f,(flow test V).U t (vector test V g)⟫_ℂ)
    (fun t => ⟪(flow test V).U t (vector test V (-g.val)),vector test V (-f.val)⟫_ℂ)
  simp only [vector_shift,gram,WeylConstruction.kernel,map_neg,AddMonoidHom.neg_apply,
    neg_neg,stationary]
  refine ⟨_,WeylVacuum.exp_shift h (-((covariance test) f f + (covariance test) g g)/2),fun t => ?_,fun t => ?_⟩
  · rw [l]; rfl
  rw [r,add_comm ((covariance test) g g)]
  exact congrArg (fun z => Complex.exp (-((covariance test) f f + (covariance test) g g)/2 + z))
    (hermitian test f (D.shift t g)).symm

def evolve (t : ℝ) (A : V.E →L[ℂ] V.E) : V.E →L[ℂ] V.E :=
  ((flow test V).U t).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp ((flow test V).U (-t)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem apply_evolve (t : ℝ) (A : V.E →L[ℂ] V.E) (x : V.E) :
    evolve test V t A x = (flow test V).U t (A ((flow test V).U (-t) x)) := rfl

theorem geometric (t : ℝ) (f : F) : evolve test V t (V.W f) = V.W (D.shift t f) := by
  apply WeylConstruction.determine (vector test V) V.total
  intro g
  rw [apply_evolve,vector_shift]
  unfold vector
  rw [← mul_apply_eq_comp,V.law,smul_apply,map_smul,
    show (flow test V).U t (V.W (f + D.shift (-t) g) V.Ω) = _ from
      vector_shift test V t (f + D.shift (-t) g)]
  have e : D.shift t (D.shift (-t) g) = g := by rw [← test.successive,add_neg_cancel,test.origin]
  have k := stationary test t f (D.shift (-t) g)
  rw [e] at k
  rw [vector,map_add,e,← mul_apply_eq_comp,V.law,smul_apply,k]

theorem mul (t : ℝ) (A B : V.E →L[ℂ] V.E) :
    evolve test V t (A*B) = evolve test V t A * evolve test V t B := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,apply_evolve,← (flow test V).add,neg_add_cancel,(flow test V).zero]

theorem inverse (t : ℝ) (A : V.E →L[ℂ] V.E) :
    evolve test V t (evolve test V (-t) A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [apply_evolve,neg_neg,← (flow test V).add,add_neg_cancel,(flow test V).zero]

theorem preserves (t : ℝ) {A : V.E →L[ℂ] V.E} (ha : A ∈ algebra test V) :
    evolve test V t A ∈ algebra test V := by
  have move (u : ℝ) {B : V.E →L[ℂ] V.E} (hb : B ∈ (Set.range (external test V)).centralizer) :
      evolve test V u B ∈ (Set.range (external test V)).centralizer := by
    rintro _ ⟨f,rfl⟩
    have e : evolve test V (-u) (external test V f) ∈ Set.range (external test V) :=
      ⟨⟨_,test.exterior (-u) _ f.property⟩,(geometric test V (-u) f).symm⟩
    have h := congrArg (evolve test V u) (hb _ e)
    rwa [mul,mul,inverse] at h
  apply (VacuumAlgebra.mem (family test V)).mpr
  intro B hb
  have h := congrArg (evolve test V t)
    (((VacuumAlgebra.mem (family test V)).mp ha) _ (move (-t) hb))
  rwa [mul,mul,inverse] at h

def expect (A : V.E →L[ℂ] V.E) := ⟪V.Ω,A V.Ω⟫_ℂ

theorem kms {A B : V.E →L[ℂ] V.E} (ha : A ∈ algebra test V) (hb : B ∈ algebra test V) :
    Boundary (fun t => expect test V (A * evolve test V t B))
      (fun t => expect test V (evolve test V t B * A)) := by
  obtain ⟨Z,h,l,r⟩ := ModularGraph.extend
    (VacuumAlgebra.pair V.Ω ∘ external test V) (generators test V)
    (VacuumAlgebra.graph_mem (family test V) V.Ω (star_mem ha))
    (VacuumAlgebra.graph_mem (family test V) V.Ω hb)
  refine ⟨Z,h,fun t => ?_,fun t => ?_⟩
  · simp only [l,VacuumAlgebra.pair,expect,mul_apply_eq_comp,apply_evolve,fixed,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  simp only [r,VacuumAlgebra.pair,star_star,expect,mul_apply_eq_comp,apply_evolve]
  rw [Stone.move (flow test V) V.Ω,fixed,← ContinuousLinearMap.adjoint_inner_left B,
    ← ContinuousLinearMap.star_eq_adjoint,Stone.move,neg_neg]

def thermal (β : ℝ) : Prop :=
  0 < β ∧ ∀ A B : V.E →L[ℂ] V.E, A ∈ algebra test V → B ∈ algebra test V →
    ∃ Z : ℂ → ℂ, Regular (fun z => Z (Complex.I * β * z)) ∧
      ∀ τ : ℝ, Z τ = expect test V (A * evolve test V (-(τ/β)) B) ∧
        Z (τ + Complex.I * β) = expect test V (evolve test V (-(τ/β)) B * A)

theorem killing_time {β : ℝ} (hβ : 0 < β) : thermal test V β := by
  refine ⟨hβ,fun A B ha hb => ?_⟩
  obtain ⟨Z,h,l,r⟩ := kms test V ha hb
  have hn : Complex.I * (β:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hβ.ne')
  refine ⟨fun z => Z (z/(Complex.I*β)),?_,fun τ => ?_⟩
  · simp only [mul_div_cancel_left₀ _ hn]
    exact h
  have e : (τ:ℂ)/(Complex.I*β) = edge (-(τ/β)) := by
    rw [div_eq_iff hn,edge]
    push_cast
    rw [mul_assoc _ Complex.I,← mul_assoc Complex.I,Complex.I_mul_I]
    field_simp
  dsimp only
  exact ⟨by rw [e]; exact l _,by rw [add_div,div_self hn,e,add_comm]; exact r _⟩

/-- A single state supplies the field equation, regular packet response
and the KMS identity on the full exterior von Neumann algebra. -/
theorem state {β : ℝ} (hβ : 0 < β) :
    ∃ v : GaussianReadings.State (covariance test), (∀ r, v.W (D.equation r) = 1) ∧
      (∀ f : F, Continuous (fun t : ℝ => ⟪v.Ω,v.W (t • f) v.Ω⟫_ℂ)) ∧ thermal test v β := by
  obtain ⟨v⟩ := reconstruct (covariance test) (positive test)
  exact ⟨v,free test v,regular test v,killing_time test v hβ⟩
end KillingReadings
end
end Theory
