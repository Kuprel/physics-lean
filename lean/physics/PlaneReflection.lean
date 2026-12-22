import math.PlaneReflection
import physics.BulkTransport

/-!
# Reflection positivity for the continuum Schwartz fields

The polynomial algebra uses arbitrary real Schwartz tests vanishing
at negative times. There is no upper bound on their time support.
At the far wall of an even torus the signed coordinate can disagree
with the reflected coordinate. The Schwartz tail removes that error.
-/
namespace Theory.PlaneReflection
open QuarticLattice MassiveGreen Finset Filter Topology
open BulkDistribution BulkTransport BulkSymmetry BulkState
open TorusReflection QuarticReflection
open PositiveTime (pairing)
open SmearFourth (Weak)
open scoped Fin.CommRing
noncomputable section
variable {n : ℕ} {t : ℝ} (ht : Weak t)

theorem action (f : Test) : Agree ht (Motion.act ht mirror (Φ ht f)) (Φ ht (reflect f)) := by
  apply BulkTransport.field
  intro ε p
  obtain ⟨R,r⟩ := far f (half_pos p)
  obtain ⟨S,s⟩ := far (reflect f) (half_pos p)
  filter_upwards [(tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*max R S))).filter_mono QuarticTori.large] with n hn
  intro i
  change |f (point i)-reflect f (point (flip n i))| ≤ _
  rcases le_or_gt ‖point i‖ R with h|h
  · rw [local_flip i (by linarith only [h,hn,le_max_left R S])]
    change |f (point i)-f (- -coord i.1,coord i.2)| ≤ _
    rw [neg_neg,← show point i = (coord i.1,coord i.2) from rfl,sub_self,abs_zero]
    exact p.le
  rcases le_or_gt ‖point (flip n i)‖ S with k|k
  · have e := local_flip (flip n i) (by linarith only [k,hn,le_max_right R S])
    rw [twice] at e
    change |f (point i)-f (θ (point (flip n i)))| ≤ _
    rw [← e,sub_self,abs_zero]
    exact p.le
  exact (abs_sub _ _).trans ((add_le_add (r _ h) (s _ k)).trans_eq (add_halves ε))

theorem covariance (f g : Test) :
    pairing ht (Φ ht f) (Φ ht g) = state ht (Φ ht (reflect g)*Φ ht f) := by
  rw [PositiveTime.pairing,mul_comm]
  exact action ht g _

def eval : Poly →ₐ[ℝ] algebra ht := MvPolynomial.aeval (fun f => Φ ht f.val)
def reflected : Poly →ₐ[ℝ] algebra ht := MvPolynomial.aeval (fun f => Φ ht (reflect f.val))

theorem read (f : FutureTest) (x : Space n) :
    (Φ ht f.val).val n x = PositiveTime.read (coeff f.val) (wall x,plus x) := by
  change (smear ht f.val).val n x = _
  rw [BulkDistribution.read,PolynomialComparison.X,TorusReflection.partition]
  have z (i : Half n) : coeff f.val (other i) = 0 := by
    rw [coeff,f.property _ (half i),mul_zero]
  simp only [z,zero_mul,sum_const_zero,add_zero]
  rfl

theorem observable (p : Poly) (n : ℕ) :
    ∃ F : MirrorState.TestR n, Measurable F ∧
      ∀ x, (eval ht p).val n x = F (wall x,plus x) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval,MvPolynomial.aeval_C]
    exact ⟨fun _ => a,measurable_const,fun _ => rfl⟩
  | add p q a b =>
    obtain ⟨F,h,u⟩ := a
    obtain ⟨G,k,v⟩ := b
    rw [map_add]
    exact ⟨fun z => F z+G z,h.add k,fun x => congrArg₂ (·+·) (u x) (v x)⟩
  | mul_X p f a =>
    obtain ⟨F,h,u⟩ := a
    rw [map_mul,show eval ht (MvPolynomial.X f) = Φ ht f.val from MvPolynomial.aeval_X _ _]
    exact ⟨fun z => F z*PositiveTime.read (coeff f.val) z,
      h.mul (by unfold PositiveTime.read; fun_prop),fun x =>
        congrArg₂ (·*·) (u x) (read ht f x)⟩

theorem matching (p : Poly) :
    Agree ht (Motion.act ht mirror (eval ht p)) (reflected ht p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval,reflected,MvPolynomial.aeval_C,MvPolynomial.aeval_C]
    exact fun _ => rfl
  | add p q a b =>
    intro G
    rw [map_add,map_add,map_add,add_mul,add_mul,map_add,map_add,a G,b G]
  | mul_X p f a =>
    intro G
    rw [map_mul (eval ht),map_mul (reflected ht),Motion.mul,mul_assoc,a,mul_left_comm,
      show eval ht (MvPolynomial.X f) = Φ ht f.val from MvPolynomial.aeval_X _ _,
      action ht f.val,show reflected ht (MvPolynomial.X f) = Φ ht (reflect f.val)
        from MvPolynomial.aeval_X _ _,mul_left_comm,mul_assoc]

/-- Reflection positivity for the whole polynomial algebra of
future-supported real Schwartz smearings. -/
theorem positive (p : Poly) : 0 ≤ state ht (reflected ht p * eval ht p) := by
  rw [← matching ht p,mul_comm]
  choose F m e using observable ht p
  apply BulkState.reflection ht _ F m
  refine Eventually.of_forall fun n => ?_
  funext z
  change (eval ht p).val n z * (eval ht p).val n (mirror.turn z) = _
  have b : wall (mirror.turn z) = wall z := by
    ext1 i
    change z (flip n i.val) = _
    rw [i.property]; rfl
  rw [e n,e n,b]
  rfl

theorem exchange (f : Test) : Agree ht (Motion.act ht axes (Φ ht f)) (Φ ht (swap f)) := by
  apply BulkTransport.field
  intro ε p
  refine Eventually.of_forall fun n i => ?_
  change |f (point i) - f (point i)| ≤ ε
  rw [sub_self,abs_zero]
  exact p.le

theorem flip_invariant {I : Type} (s : Finset I) (f : I → Test) :
    state ht (∏ i ∈ s, Φ ht (reflect (f i))) = state ht (∏ i ∈ s, Φ ht (f i)) :=
  (transport ht mirror s f _ (fun i => action ht (f i))).symm

theorem swap_invariant {I : Type} (s : Finset I) (f : I → Test) :
    state ht (∏ i ∈ s, Φ ht (swap (f i))) = state ht (∏ i ∈ s, Φ ht (f i)) :=
  (transport ht axes s f _ (fun i => exchange ht (f i))).symm

/-- Quarter-turn symmetry of the square cutoff survives the limit. -/
theorem quarter_turn {I : Type} (s : Finset I) (f : I → Test) :
    state ht (∏ i ∈ s, Φ ht (reflect (swap (f i)))) = state ht (∏ i ∈ s, Φ ht (f i)) :=
  (flip_invariant ht s (fun i => swap (f i))).trans (swap_invariant ht s f)

end
end Theory.PlaneReflection
