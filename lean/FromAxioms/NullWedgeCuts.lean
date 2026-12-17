import FromAxioms.NullWedgeMotion
import FromAxioms.CyclicComplement
import FromAxioms.FiniteCutReduction

/-!
# Nested wedge algebras and their modular groups

The algebras are double commutants of translated scalar Weyl operators.
The boost about each translated cut is identified on the whole domain
of the modular operator. We use a rigid shift of the null plane here.
-/
namespace FromAxioms.NullWedge
noncomputable section
open WedgeTest WedgeBoost WedgeCorrelation WeylVacuum WedgeGroup
  CyclicIsometry CutEntropy RelativeGraph ImaginaryTime
open scoped ClosedSubmodule NNReal InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Spectrum} (V : Vacuum S H)

theorem norm_vacuum : ‖V.Ω‖ = 1 := by
  have e := V.gaussian 0
  have h : cov S 0 0 = 0 := by simp [cov,packet]
  rw [V.unit,one_apply_eq_self,characteristic,h,neg_zero,zero_div,Complex.exp_zero] at e
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),e]
  exact Real.sqrt_one

theorem shifted_vector (t : ℝ) (f : Test) :
    (translateBy V t).conjStarAlgEquiv (V.W f) V.Ω =
      translateBy V t (vector V f) := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,inverse,vacuum]
  rfl

def shifted (t : ℝ) : Vacuum S H where
  Ω := V.Ω
  W f := (translateBy V t).conjStarAlgEquiv (V.W f)
  unit := by rw [V.unit,map_one]
  adj f := by rw [← map_star,V.adj]
  weyl f g := by rw [← map_mul,V.weyl,map_smul]
  gaussian f := by
    rw [shifted_vector]
    exact (show inner ℂ V.Ω (translateBy V t (vector V f)) = inner ℂ V.Ω (vector V f) by
      conv_lhs => lhs; rw [← vacuum V t]
      rw [LinearIsometryEquiv.inner_map_map]).trans (V.gaussian f)
  cyclic := by
    intro x hx
    apply (translateBy V t).symm.injective
    rw [map_zero]
    apply V.cyclic
    intro f
    rw [← LinearIsometryEquiv.inner_map_eq_flip]
    simpa only [shifted_vector,vector] using hx f

theorem vector_at (t : ℝ) (f : Test) :
    vector (shifted V t) f = translateBy V t (vector V f) :=
  shifted_vector V t f

theorem weyl_step (b : ℝ≥0) (f : Test) :
    (shifted V b).W f = V.W (advance b f) := by
  let L := (shifted V b).W f
  let R := V.W (advance b f)
  have h (g : Test) : L (vector (shifted V b) g) = R (vector (shifted V b) g) := by
    change (shifted V b).W f (vector (shifted V b) g) = V.W _ (vector (shifted V b) g)
    have mul (W : Vacuum S H) (a c : Test) :
        W.W a (vector W c) = factor S a c • vector W (a+c) := by
      rw [vector,← mul_apply_eq_comp,W.weyl,smul_apply]
      rfl
    rw [mul,vector_at,vector_at,positive,positive,mul,factor,factor,together]
    rfl
  have e := full (a:=vector (shifted V b)) (shifted V b).cyclic
    (S:=LinearMap.eqLocus L.toLinearMap R.toLinearMap)
    (isClosed_eq L.continuous R.continuous) h
  exact ContinuousLinearMap.ext fun x => (show x ∈ LinearMap.eqLocus L.toLinearMap R.toLinearMap
    by rw [e]; exact Submodule.mem_top)

theorem weyl_later (t : ℝ) (b : ℝ≥0) (f : Test) :
    (shifted V (t+b)).W f = (shifted V t).W (advance b f) := by
  have e : translateBy V (t+b) = (translateBy V b).trans (translateBy V t) := by
    ext x
    exact (group V t b x).symm
  change (translateBy V (t+b)).conjStarAlgEquiv (V.W f) =
    (translateBy V t).conjStarAlgEquiv (V.W (advance b f))
  rw [e,← weyl_step V b f]
  rfl

def right (t : ℝ) := algebra (shifted V t)
def left (t : ℝ) := (right V t).commutant

theorem shrinking : Antitone (right V) := by
  intro t u h T hT
  let b : ℝ≥0 := ⟨u-t,sub_nonneg.mpr h⟩
  have e : u = t+b := by change u = t + (u-t); ring
  apply (VacuumAlgebra.mem (WeylVacuum.family (shifted V t))).mpr
  intro B hb
  apply ((VacuumAlgebra.mem (WeylVacuum.family (shifted V u))).mp hT) B
  rintro _ ⟨f,rfl⟩
  rw [e,weyl_later]
  exact hb _ ⟨_,rfl⟩

theorem growing : Monotone (fun t => (left V t).toStarSubalgebra) := by
  intro t u h B hb
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun T hT =>
    VonNeumannAlgebra.mem_commutant_iff.mp (show B ∈ (right V t).commutant from hb)
      T (shrinking V h hT)

theorem total_right (t : ℝ) : Total (fun T : right V t => T.val V.Ω) := by
  intro x hx
  apply (shifted V t).cyclic
  intro f
  exact hx ⟨_,VacuumAlgebra.gen (WeylVacuum.family (shifted V t)) f⟩

theorem total_left (t : ℝ) : Total (fun T : left V t => T.val V.Ω) :=
  commutant_total (M:=right V t) (fun _ h => separating (shifted V t) h)

theorem cyclic (t : ℝ) : Cyclic (left V t).toStarSubalgebra V.Ω := by
  apply cyclic_of_total (M:=left V t) (total_left V t)
  rw [left,VonNeumannAlgebra.commutant_commutant]
  exact total_right V t

theorem boost_at (t s : ℝ) (x : H) :
    (U (shifted V t)).U s x = (motion V).about t s x := by
  refine determine (a:=vector (shifted V t)) (shifted V t).cyclic
    (A:=((U (shifted V t)).U s).toLinearIsometry)
    (B:=((motion V).about t s).toLinearIsometry) (fun f => ?_) x
  change (U (shifted V t)).U s (vector (shifted V t) f) =
    translateBy V t ((U V).U s (translateBy V (-t) (vector (shifted V t) f)))
  rw [vacuum_vector,vector_at,vector_at,group,neg_add_cancel,origin,vacuum_vector]

theorem modular (t : ℝ) (x w : H) :
    VacuumAlgebra.modular V.Ω (right V t) x w ↔
      ∀ a : H, ModularStrip.Boundary
        (fun s => ⟪a,(motion V).about t s x⟫_ℂ)
        (fun s => ⟪a,(motion V).about t s w⟫_ℂ) := by
  simpa only [Imaginary,boost_at] using! modular_boost (shifted V t) x w

def graphs := RelativeGraph.family (A:=left V) (growing V) V.Ω (norm_vacuum V) (cyclic V)

end
end FromAxioms.NullWedge
