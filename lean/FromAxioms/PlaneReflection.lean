import FromAxioms.BulkTransport

/-!
# Reflection positivity for the continuum Schwartz fields

The polynomial algebra uses arbitrary real Schwartz tests vanishing
at negative times. There is no upper bound on their time support.
At the far wall of an even torus the signed coordinate can disagree
with the reflected coordinate. The Schwartz tail removes that error.
-/
namespace FromAxioms.PlaneReflection
open QuarticLattice MassiveGreen Finset Filter Topology
open BulkDistribution BulkTransport BulkSymmetry BulkState
open TorusReflection QuarticReflection
open PositiveTime (pairing)
open SmearFourth (Weak)
open scoped Fin.CommRing
noncomputable section
variable {n : ℕ} {t : ℝ} (ht : Weak t)

def θ : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

def reflect : Test →L[ℝ] Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ θ

theorem local_flip (i : Site n) (p : 2*‖point i‖ < (n:ℝ)+1) :
    point (flip n i) = θ (point i) := by
  have h : 2*|coord i.1| < (n:ℝ)+1 := by
    rw [Prod.norm_def,Real.norm_eq_abs] at p
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) p
  rw [location] at h
  have a : index (-i.1) = -index i.1 := by
    have q := interior (n := n) (-index i.1) (by
      rw [Int.cast_neg,neg_mul,abs_neg]; exact h)
    rwa [Int.cast_neg,BulkTransport.cast] at q
  change (coord (-i.1),coord i.2) = (-coord i.1,coord i.2)
  rw [location,a,Int.cast_neg,neg_mul,location i.1]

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

abbrev FutureTest := {f : Test // ∀ x : Plane, x.1 < 0 → f x = 0}
abbrev Poly := MvPolynomial FutureTest ℝ

def eval : Poly →ₐ[ℝ] algebra ht := MvPolynomial.aeval (fun f => Φ ht f.val)
def reflected : Poly →ₐ[ℝ] algebra ht := MvPolynomial.aeval (fun f => Φ ht (reflect f.val))

theorem half (i : Half n) : coord (other i).1 < 0 := by
  have u := i.property
  change i.val.1.val < (-i.val.1).val at u
  have k : i.val.1 ≠ 0 := by intro e; simp [e] at u
  rw [Fin.val_neg,if_neg k] at u
  have h := i.val.1.isLt
  have z : 0 < i.val.1.val := Nat.pos_of_ne_zero (fun e => k (Fin.ext e))
  change coord (-i.val.1) < 0
  rw [coord,Fin.val_neg,if_neg k,if_neg (by omega)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast (show
    0 < (n+1)*(n+1)-((n+1)*(n+1)-i.val.1.val) by omega))) (spacing_pos n)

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

/-- Exchange the two axes, including their bond directions. -/
def axes : Motion where
  p n := Equiv.prodComm _ _
  iso n i j := by
    let p : Equiv.Perm (Site n) := Equiv.prodComm _ _
    let b := p.prodCongr (Equiv.swap (0:Fin 2) 1)
    have a (e : Site n × Fin 2) (k : Site n) :
        gradient n (b e) (p k) = gradient n e k := by
      have y : neighbor (p e.1) (Equiv.swap (0:Fin 2) 1 e.2) = p (neighbor e.1 e.2) := by
        obtain ⟨z,d⟩ := e
        fin_cases d <;> simp [neighbor,p]
      simp only [QuarticLattice.gradient,Matrix.of_apply,
        show b e = (p e.1,Equiv.swap (0:Fin 2) 1 e.2) from rfl,y,Equiv.apply_eq_iff_eq]
    change precision n 1 (p i) (p j) = _
    simp only [precision,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,
      Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial]
    congr 1
    rw [← Equiv.sum_comp b (fun e => gradient n e (p i) * gradient n e (p j))]
    exact sum_congr rfl fun e _ => by rw [a,a]

def swap : Test →L[ℝ] Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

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
end FromAxioms.PlaneReflection
