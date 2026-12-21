import checks.CheckWardEntries

/-!
# The physical two-point response for a trace plus a stress entry

Both orders of the mixed term reduce to the same even function by
translation and permutation of the selected fields.
-/
namespace WilsonPublicCheck.Stress
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Trace WilsonAxes
open Reflected.EuclideanData (placeFirst placeFirst_eq placeFirst_separated)
variable {z : Spacetime} {x : Points 2}

open Sparse

theorem ordered {r : ℝ} (p : 0 < r) (u v : Space) :
    StrictMono fun i => time (points (site u 0,site v r) i) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> try exact False.elim ((by decide : ¬ _) e)
  change time (site u 0) < time (site v r)
  rw [site_time,site_time]
  exact p

theorem square_pair (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) (P : Phases T)
    {t : ℝ} (p : 0 < t) (c : ℝ) (u v : Space) :
    (combined P c).pairKernel P (1+t) (site u 0,site v 0) =
    traced T t (v-u) + c^2 * (energy P).pairKernel P (1+t) (site u 0,site v 0)
      + 2*c*mixed T t (v-u) := by
  let y := points (site u 0,site v (1+t))
  have q : 0 < 1+t := by positivity
  have s : StrictMono fun i => time (y i) := ordered q u v
  have e := strict_separated s
  have f : ‖y 1-y 0‖ = JointShell.distance t (v-u) := Trace.distance u v (1+t)
  have j : time (y 1-y 0) = 1+t := by
    change time (site v (1+t)) - time (site u 0) = 1+t
    rw [site_time,site_time,sub_zero]
  have r : G T (y 1-y 0) timeAxis timeAxis = mixed T t (v-u) :=
    entry_value h b a W p f (by rw [j])
  have l : G T (y 0-y 1) timeAxis timeAxis = mixed T t (v-u) := by
    apply entry_value h b a W p ((norm_sub_rev _ _).trans f)
    rw [← neg_sub (y 1) (y 0),show time (-(y 1-y 0)) = -time (y 1-y 0) by rfl,j,neg_sq]
  rw [on_sites _ P q,on_sites _ P q,trace_value h b a W P p]
  let k := T.stress timeAxis timeAxis
  change (two (T:=T) (T.centeredTrace+(c:ℂ) • k)
      (T.centeredTrace+(c:ℂ) • k) y).re = _ + c^2*(two (T:=T) k k y).re + _
  rw [expand_square h a e,centered_radial h b a W P e,f,
    left_shift h P s timeAxis timeAxis,right_shift h P s timeAxis timeAxis,l,r]
  ring

theorem physical_square (h : T.Reconstructed) (b : T.TraceTest) (a : TableLaws T)
    (W : T.StressWardLaws) (P : Phases T)
    {v w : T.H.carrier} {L : ℝ} (f : Tendsto (energy P).vectors atTop (𝓝 v))
    (j : Tendsto (combined P (L^2)).vectors atTop (𝓝 w)) {t : ℝ} (p : 0 < t) (u : Space) :
    WardRadial.read (jointData h w) t u = traced T t u +
      L^4*WardRadial.read (jointData h v) t u + 2*L^2*mixed T t u := by
  have z := (combined P (L^2)).physical h P j p u
  have d := (energy P).physical h P f p u
  have k := square_pair h b a W P p (L^2) 0 u
  have r := square_pair h b a W P p (L^2) u 0
  simp only [site_origin,sub_zero,zero_sub,show mixed T t (-u) = mixed T t u by
    simp only [mixed,WardRadial.tensor,WardRadial.total,norm_neg],
    show traced T t (-u) = traced T t u by
    simp only [traced,WardRadial.scalar,WardRadial.total,norm_neg]] at k r
  rw [k,r] at z
  linear_combination z / 2 - L^4 * d / 2

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.ordered
#print axioms WilsonPublicCheck.Stress.square_pair
#print axioms WilsonPublicCheck.Stress.physical_square
