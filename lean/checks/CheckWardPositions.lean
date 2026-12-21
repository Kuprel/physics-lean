import checks.CheckWardSampling

/-!
# Moving either stress insertion to the origin

A common shift of real spatial coordinates and a common shift of the
imaginary heights leave the physical two-point value unchanged. The
order of the two time coordinates is preserved.
-/
namespace WilsonPublicCheck.Stress
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Sparse Trace
variable {x : Points 2}

def base (x : Points 2) : Points 2 :=
  WithLp.toLp 2 fun i => site (spatial (x i)) 0

theorem euclidean_ray (P : Phases T) (v : Fin 2 → C.Token) (s : StrictMono fun i => time (x i))
    (b : Spacetime) :
    ray P T.selected v (fun i => time (x i) + time b) 1 (base x + offset 2 (site (spatial b) 0)) =
    T.correlation (some T.selected) (T.project ∘ v) (x + offset 2 b) := by
  have u : StrictMono fun i => time ((x + offset 2 b) i) :=
    fun _ _ h => add_lt_add_left (s h) (time b)
  have f : imaginaryTimes (x + offset 2 b) =
      complexShift 1 (fun i => time (x i) + time b) (base x + offset 2 (site (spatial b) 0)) := by
    funext i
    change ((time (x i) + time b : ℝ) : ℂ) * Complex.I =
      ((time (site (spatial (x i)) 0) + time (site (spatial b) 0) : ℝ) : ℂ) + _
    simp [site_time]
  have e : spatialPoints (x + offset 2 b) =
      spatialPoints (base x + offset 2 (site (spatial b) 0)) := by
    funext i
    change spatial (x i)+spatial b =
      spatial (site (spatial (x i)) 0) + spatial (site (spatial b) 0)
    rw [site_space,site_space]
  rw [← (P.source T.selected).euclidean _ _ _ u,f,e]
  rfl

theorem common_shift (h : T.Reconstructed) (P : Phases T) (a c : T.Field 4)
    (s : StrictMono fun i => time (x i)) (b : Spacetime) :
    (two (T:=T) a c (x+offset 2 b)).re = (two (T:=T) a c x).re := by
  let u : Fin 2 → T.Tag := ![⟨4,a⟩,⟨4,c⟩]
  choose v e using fun i => h.represents (u i)
  have j : T.project ∘ v = u := funext e
  have r := euclidean_ray P v s 0
  have z : offset 2 (site (spatial 0) 0) = 0 := by
    change offset 2 (site 0 0) = 0
    rw [site_origin]
    rfl
  rw [z,add_zero,show offset 2 0 = 0 from rfl,add_zero,show time 0 = 0 from rfl] at r
  simp only [add_zero] at r
  have k := same_ray P T.selected v _ (time b) (site (spatial b) 0) s zero_lt_one (base x)
  rw [euclidean_ray P v s b,r,j] at k
  exact k

theorem on_sites (U : Insertion T) (P : Phases T) {r : ℝ} (p : 0 < r) (u v : Space) :
    U.pairKernel P r (site u 0,site v 0) =
      (two (T:=T) U.val U.val (points (site u 0,site v r))).re := by
  let x := points (site u 0,site v r)
  let y := points (site u 0,site v 0)
  have t (i : Fin 2) : time (x i) = r * stepTime 1 i := by
    fin_cases i
    · change time (site u 0) = r * 0
      rw [site_time,mul_zero]
    change time (site v r) = r * 1
    rw [site_time,mul_one]
  have s : StrictMono (fun i => time (x i)) := by
    simp_rw [t]
    exact fun _ _ q => mul_lt_mul_of_pos_left (steps q) p
  have g : imaginaryTimes x = complexShift r (stepTime 1) y := by
    funext i
    have e : time (y i) = 0 := by
      fin_cases i
      · exact site_time _ _
      exact site_time _ _
    change (time (x i):ℂ) * Complex.I = (time (y i):ℂ) + _
    rw [e,t,Complex.ofReal_zero,zero_add]
  have j : spatialPoints x = spatialPoints y := by
    funext i
    fin_cases i
    · rfl
    change spatial (site v r) = spatial (site v 0)
    rw [site_space,site_space]
  have e : (![⟨4,U.val⟩,⟨4,U.val⟩] : Fin 2 → T.Tag) = fun _ => ⟨4,U.val⟩ := by
    funext i
    fin_cases i <;> rfl
  rw [two,e,← (P.source T.selected).euclidean 2 _ _ s,g,j]
  rfl

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.base
#print axioms WilsonPublicCheck.Stress.euclidean_ray
#print axioms WilsonPublicCheck.Stress.common_shift
#print axioms WilsonPublicCheck.Stress.on_sites
