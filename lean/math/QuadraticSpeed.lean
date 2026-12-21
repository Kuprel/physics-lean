import math.QuadraticRescale
import math.GalerkinStability

/-!
# Strong sudden limit for arbitrary bilocal profiles

In the frame of the rescaled pulse the packet labels freeze as the
duration tends to zero. Different insertion times in the limiting
problem may still have noncommuting generators.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators Galerkin Filter Topology PairRemoval
open PacketFamily (Act Stationary)
open CompactDrive (covered Covers)
open scoped InnerProductSpace ComplexConjugate

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : ℂ} {x : I → H}
  {f : Prep I → K} {α : Act I} (m : Model t x f) (J : Pulse I)
  [CompleteSpace H] (h : Stationary α x)

include m in
theorem slowed_word (r ε : ℝ) (p : Prep I) :
    Tendsto (fun i : ℝ × ℝ => insertions ((J.slow h i.1).legs i.2)
      ((J.slow h i.1).amplitude i.2) t x f p) (𝓝 ε ×ˢ 𝓝 r)
      (𝓝 (insertions ((J.slow h ε).legs r) ((J.slow h ε).amplitude r) t x f p)) := by
  have w : Tendsto (fun i : ℝ × ℝ => i.1*i.2) (𝓝 ε ×ˢ 𝓝 r) (𝓝 (ε*r)) :=
    tendsto_fst.mul tendsto_snd
  apply tendsto_finsetSum _ fun j _ => ?_
  have c := (((J.path h).continuous_amplitude j).tendsto r).comp
    (tendsto_snd (f := 𝓝 ε))
  have u := create_cont m (z := fun z => (J.path h).legs z j)
    ((J.path h).continuous_legs j) p
  have v := destroy_cont (z := fun z => (J.path h).legs z j) (t := t) (f := f)
    ((J.path h).continuous_legs j) p
  exact (c.smul ((u.tendsto _).comp w)).add
    ((Complex.continuous_conj.continuousAt.tendsto.comp c).smul ((v.tendsto _).comp w))

theorem Model.speeds (ε : ℝ) :
    Approaches (𝓝 ε) (fun d => m.test (J.slow h d)) (m.test (J.slow h ε)) := by
  intro r y
  refine induction (P := fun v => Tendsto
    (fun i : ℝ × ℝ => (m.test (J.slow h i.1) i.2 v).val) (𝓝 ε ×ˢ 𝓝 r)
    (𝓝 (m.test (J.slow h ε) r v).val)) ?_ ?_ ?_ ?_ y
  · intro p
    simp only [m.on_word]
    exact (slowed_word m J h r ε p).const_smul _
  · simp only [map_zero,Submodule.coe_zero]
    exact tendsto_const_nhds
  · intro y z a b
    simp only [map_add,Submodule.coe_add]
    exact a.add b
  intro c y a
  simp only [map_smul,Submodule.coe_smul_of_tower]
  exact a.const_smul _

variable [CompleteSpace K]

theorem Model.slow_continuous (a b : ℝ) (y : K) :
    Continuous (fun ε => m.propagator (J.slow h ε) a b y) :=
  continuous_iff_continuousAt.mpr fun ε =>
    (m.system _).continuous_dependence (m.speeds J h ε) (fun d => m.system (J.slow h d)) a b y

theorem Model.sudden {R : ℝ} (c : Covers J.profile R) (y : K) :
    Tendsto (fun ε : Set.Ioi (0:ℝ) => m.scatter h (J.compress ε.property) y)
      (comap (fun ε : Set.Ioi (0:ℝ) => ε.val) (𝓝 0))
      (𝓝 (m.propagator (J.slow h 0) (-R) R y)) := by
  refine (((m.slow_continuous J h (-R) R y).tendsto 0).comp tendsto_comap).congr'
    (Eventually.of_forall fun ε => ?_)
  dsimp only [Function.comp_apply]
  rw [m.at_radius h _ (J.cover_smaller c ε.property),← mul_neg]
  exact (m.rescale J h ε.property (-R) R y).symm

end
end Theory.QuadraticWords
