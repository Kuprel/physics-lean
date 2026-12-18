import math.SchrodingerSeries
import math.SchrodingerWeak

/-!
# Schrödinger evolution in the interaction picture

Let F be any strongly continuous unitary group and V a strongly
continuous family of bounded operators. Test the differential equation
only on a dense F-invariant family in the free domain. Pulling back by F
turns the weak equation into an ordinary strong vector equation, even
for initial data outside the free domain.
-/
namespace Theory.SchrodingerMath.Interaction
noncomputable section
open Complex Stone Series
open scoped InnerProductSpace
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (F : Flow E) {V : ℝ → E →L[ℂ] E}

/-- Values and free actions on a family of test vectors. -/
structure Tests (F : Flow E) (T A : D → E) : Prop where
  dense : DenseRange T
  graph : ∀ x, (T x,A x) ∈ (generator F).graph
  invariant : ∀ x t, ∃ y, T y = F.U t (T x)

/-- Only the free Hamiltonian acts on the test. The bounded term
can act directly on the evolving state. -/
def Tested (T A : D → E) (V : ℝ → E →L[ℂ] E) (ψ : ℝ → E) : Prop :=
  Continuous ψ ∧ ∀ x t, HasDerivAt (fun s => ⟪T x,ψ s⟫_ℂ)
    (-I * (⟪A x,ψ t⟫_ℂ + ⟪T x,V t (ψ t)⟫_ℂ)) t

def pull (ψ : ℝ → E) (t : ℝ) := F.U (-t) (ψ t)
def push (φ : ℝ → E) (t : ℝ) := F.U t (φ t)

theorem push_pull (ψ : ℝ → E) : push F (pull F ψ) = ψ := by
  funext t
  rw [push,pull,← F.add,add_neg_cancel,F.zero]

theorem pull_push (φ : ℝ → E) : pull F (push F φ) = φ := by
  funext t
  rw [pull,push,← F.add,neg_add_cancel,F.zero]

def op (t : ℝ) : E →L[ℂ] E := (F.U t).toLinearIsometry.toContinuousLinearMap

def rotate (V : ℝ → E →L[ℂ] E) (t : ℝ) :=
  (op F (-t)).comp ((V t).comp (op F t))

theorem rotate_apply (t : ℝ) (x : E) :
    rotate F V t x = F.U (-t) (V t (F.U t x)) := rfl

def Picture (V : ℝ → E →L[ℂ] E) (φ : ℝ → E) : Prop :=
  ∀ t, HasDerivAt φ (-I • rotate F V t (φ t)) t

theorem rotate_symm (hs : ∀ t, (V t).toLinearMap.IsSymmetric) (t : ℝ) :
    (rotate F V t).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪F.U (-t) (V t (F.U t x)), y⟫_ℂ = ⟪x, F.U (-t) (V t (F.U t y))⟫_ℂ
  rw [← Stone.move F, Stone.move F x, neg_neg]
  exact hs t _ _

variable [CompleteSpace E]

theorem push_cont {φ : ℝ → E} (hc : Continuous φ) : Continuous (push F φ) :=
  Regular.apply (L := op F) (fun x => F.strong x) hc

theorem pull_cont {ψ : ℝ → E} (hc : Continuous ψ) : Continuous (pull F ψ) :=
  Regular.apply (L := fun t => op F (-t)) (fun x => (F.strong x).comp continuous_neg) hc

theorem rotate_regular (h : Regular V) : Regular (rotate F V) :=
  fun x => pull_cont F (h.apply (F.strong x))

/-- Recover a vector derivative from a continuous candidate and a
dense set of scalar derivatives by integrating the candidate first. -/
theorem vector_derivative {T : D → E} (hd : DenseRange T)
    {u v : ℝ → E} (hc : Continuous v)
    (h : ∀ x t, HasDerivAt (fun s => ⟪T x,u s⟫_ℂ) ⟪T x,v t⟫_ℂ t) :
    ∀ t, HasDerivAt u (v t) t := by
  let w (t : ℝ) := u 0 + ∫ s in (0:ℝ)..t, v s
  have dw (t : ℝ) : HasDerivAt w (v t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have same (x : D) (t : ℝ) : ⟪T x,u t⟫_ℂ = ⟪T x,w t⟫_ℂ := by
    have d (s : ℝ) : HasDerivAt (fun r => ⟪T x,u r⟫_ℂ - ⟪T x,w r⟫_ℂ) 0 s := by
      apply ((h x s).sub ((hasDerivAt_const s (T x)).inner ℂ (dw s))).congr_deriv
      simp
    have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    exact sub_eq_zero.mp (by simpa [w] using eq)
  have eq : u = w := by
    funext t
    apply ext_inner_left ℂ
    intro y
    exact hd.induction_on y
      (p := fun z => ⟪z,u t⟫_ℂ = ⟪z,w t⟫_ℂ)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      (fun x => same x t)
  rw [eq]
  exact dw

variable {T A : D → E} {ψ : ℝ → E}

omit [CompleteSpace E] in
theorem Tests.rate (b : Tests F T A) (x : D) (s : ℝ) :
    HasDerivAt (fun r => F.U r (T x)) (-I • F.U s (A x)) s := by
  obtain ⟨z,hx,ha⟩ := (generator F).mem_graph_iff.mp (b.graph x)
  rw [← show z.val = T x from hx,← show generator F z = A x from ha]
  exact Stone.schrodinger F z s

/-- Differentiating a moving free test cancels the two unbounded
terms. The remaining bounded term is continuous along the orbit. -/
theorem to_picture (b : Tests F T A) (h : Regular V) (q : Tested T A V ψ) :
    Picture F V (pull F ψ) := by
  apply vector_derivative (v := fun t => -I • rotate F V t (pull F ψ t)) b.dense
    (continuous_const.smul ((rotate_regular F h).apply (pull_cont F q.1)))
  intro x s
  obtain ⟨y,hy⟩ := b.invariant x s
  have e : A y = F.U s (A x) := by
    obtain ⟨z,hx,ha⟩ := (generator F).mem_graph_iff.mp (b.graph x)
    have he : T y = F.U s z.val := by rw [hy,show z.val = T x from hx]
    have p := (generator F).mem_graph_snd_inj (b.graph y)
      ((generator F).mem_graph ⟨_,Stone.invariant F z s⟩) he
    rw [← show generator F z = A x from ha,← Stone.commute]
    exact p
  have d := q.2 y s
  rw [hy,e] at d
  simp only [pull,Stone.move,neg_neg]
  refine (moving_test (Tests.rate F b x s) q.1.continuousAt d).congr_deriv ?_
  rw [inner_smul_left,inner_smul_right,rotate_apply,Stone.move,neg_neg,← F.add,
    add_neg_cancel,F.zero,map_neg,conj_I]
  ring

/-- The converse needs no differentiability of the original vector.
Move the free group onto the fixed test. -/
theorem from_picture (b : Tests F T A) {φ : ℝ → E} (d : Picture F V φ) :
    Tested T A V (push F φ) := by
  refine ⟨push_cont F (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt),?_⟩
  intro x t
  have p : HasDerivAt (fun s => F.U (-s) (T x)) (I • F.U (-t) (A x)) t := by
    simpa only [Function.comp_def,one_smul,neg_smul,neg_neg] using
      (Tests.rate F b x (-t)).scomp t (hasDerivAt_id' t).neg
  simp only [push,Stone.move F]
  refine (p.inner ℂ (d t)).congr_deriv ?_
  rw [inner_smul_right,inner_smul_left,conj_I,rotate_apply,LinearIsometryEquiv.inner_map_map]
  ring

theorem picture_iff (b : Tests F T A) (h : Regular V) :
    Tested T A V ψ ↔ Picture F V (pull F ψ) := by
  refine ⟨to_picture F b h,fun d => ?_⟩
  simpa only [push_pull] using from_picture F b d

end
end Theory.SchrodingerMath.Interaction
