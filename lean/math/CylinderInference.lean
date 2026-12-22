import math.CylinderReturns
import math.CylinderGeometry
import math.ScalarOptimum
import math.ThreeReturnClock
import math.SixStateGeometry

/-!
# Identifying the dimension from normalized cylinder packets

The two sets of observations can come from different realizations.
In particular one can compare the radial mode sum with the boundary
tensor construction. The three-return test uses time evolution.
The shell test measures only pairwise probabilities.
-/
namespace Theory.Cylinder.Inference
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set

def radius (u : ℝ) (h : 0 < u) : Radius := (Radius.exists_height h.le).choose

theorem height {u : ℝ} (h : 0 < u) : (radius u h).height = u :=
  (Radius.exists_height h.le).choose_spec

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {n : ℕ}

def direction (a : Shell n) (i : Fin n) : Sphere :=
  ⟨a.axis i,mem_sphere_zero_iff_norm.mpr (a.unit i)⟩

def location (a : Shell n) (i : Fin n) : Slice :=
  point (radius a.u a.positive) (direction a i)

def observations (B : Model H) (a : Shell n) (i j : Fin n) :=
  B.compareAt (a.d-2) (radius a.u a.positive) (radius a.u a.positive)
    (direction a i) (direction a j)

theorem measured (B : Model H) (a : Shell n) : observations B a = a.table := by
  funext i j
  rw [observations,B.angular,height,Nat.sub_add_cancel a.valid]
  rfl

theorem metric (a : Shell n) (i j : Fin n) :
    dist (location a i) (location a j) = a.distance i j := by
  rw [location,location,← arcosh_cosh dist_nonneg,cosh_slice,shell_base,height,Shell.distance]
  unfold cosine direction
  congr 1
  dsimp
  ring

theorem distinct (a : Shell n) : Function.Injective (location a) := by
  intro i j h
  have k := congrArg Rapidity.vec h
  change (radius a.u a.positive).scale • a.axis i =
    (radius a.u a.positive).scale • a.axis j at k
  have ne : (radius a.u a.positive).scale ≠ 0 := by
    have e := height a.positive
    rw [Radius.height] at e
    exact fun z => a.positive.ne' (e.symm.trans (by simp [z]))
  exact a.distinct (smul_right_injective _ ne k)

theorem six (B : Model H) (C : Model K) (hn : 6 ≤ n) (a b : Shell n) :
    observations B a = observations C b ↔
      a.d = b.d ∧ ∃ T : Slice ≃ᵢ Slice, ∀ i, T (location a i) = location b i := by
  have iff := geometry_iff B C (a.d-2) (fun _ => radius a.u a.positive)
    (fun _ => radius b.u b.positive) (direction a) (direction b)
  constructor
  · intro h
    have d := (SixStateGeometry.recover hn a b (by rwa [← measured B,← measured C b])).1
    refine ⟨d,iff.mp fun i j => ?_⟩
    have k := congrFun (congrFun h i) j
    unfold observations at k
    rwa [← d] at k
  rintro ⟨d,h⟩
  funext i j
  unfold observations
  rw [← d]
  exact iff.mpr h i j

theorem five (B : Model H) (C : Model K) :
    ∃ a b : Shell 5, observations B a = observations C b ∧ a.d = 2 ∧ b.d = 4 ∧
      ∀ i j, i ≠ j → dist (location a i) (location a j) = arcosh 7 ∧
        dist (location b i) (location b j) = arcosh 3 := by
  obtain ⟨a,b,h,d,e,r⟩ := SixStateGeometry.ambiguity
  refine ⟨a,b,by rwa [measured,measured],d,e,?_⟩
  simpa only [metric] using r

variable [CompleteSpace H] [CompleteSpace K]

def reading (B : Model H) (x : Sphere) (a : Clock) (j : ℕ) :=
  B.afterTime (a.d-2) (radius a.u a.positive) x (j*a.step)

theorem returns (B : Model H) (x : Sphere) (a : Clock) : reading B x a = a.read := by
  funext j
  rw [reading,B.temporal,height,Nat.sub_add_cancel a.valid]
  rfl

theorem three (B : Model H) (C : Model K) (x y : Sphere) (a b : Clock)
    (h₁ : reading B x a 1 = reading C y b 1)
    (h₂ : reading B x a 2 = reading C y b 2)
    (h₃ : reading B x a 3 = reading C y b 3) :
    a = b ∧ reading B x a = reading C y b := by
  simp only [returns] at *
  have e := ThreeReturns.rigidity h₁ h₂ h₃
  exact ⟨e,congrArg Clock.read e⟩

theorem two (B : Model H) (C : Model K) (x y : Sphere) :
    ∃ a b : Clock, a.d ≠ b.d ∧ reading B x a 1 = reading C y b 1 ∧
      reading B x a 2 = reading C y b 2 ∧ reading B x a 3 ≠ reading C y b 3 := by
  simp only [returns]
  exact ThreeReturns.solution.2

/-- The experiment fixes the return at π and allows error at a second time. -/
def separates (B : Model H) (z : Sphere) (d : ℕ) (b t ε : ℝ) : Prop :=
  ∃ cutoff : Set ℝ, ∀ p : ℕ, ∀ r : Radius, 0 < r.height → B.afterTime p r z π = b →
    ∀ y : ℝ, |y - B.afterTime p r z t| ≤ ε → (y ∈ cutoff ↔ p+2 ≤ d)

theorem separation_iff (B : Model H) (z : Sphere) (d : ℕ) (b t ε : ℝ) :
    separates B z d b t ε ↔ decodes d b (aperture t) ε := by
  have hπ : aperture π = 1 := by rw [aperture,cos_pi]; norm_num
  simp only [separates,Model.temporal,hπ]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,fun j hj u hu => ?_⟩
    have k := h (j-2) (radius u hu) (by rwa [height])
    rw [height,Nat.sub_add_cancel hj] at k
    exact k
  rintro ⟨s,h⟩
  exact ⟨s,fun p r hr => h (p+2) (by omega) r.height hr⟩

theorem threshold (B : Model H) (z : Sphere) {d : ℕ} (hd : 2 ≤ d) {b t ε : ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (ht : aperture t ∈ Ioo (0:ℝ) 1) (he : 0 ≤ ε) :
    separates B z d b t ε ↔ 2*ε < separation d b (aperture t) :=
  (separation_iff B z d b t ε).trans ((ScalarSeparation.threshold hd hb ht).2 ε he)

end
end Theory.Cylinder.Inference
