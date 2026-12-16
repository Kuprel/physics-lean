import FromAxioms.HeatInsertions

/-!
# Joint evolution with any finite number of bounded insertions

An interior Schwarz estimate makes the mixed increment in time and
state quadratic. Thus one can propagate a holomorphic state through
another time gap, even though the evolution need only be strongly
continuous on the real boundary.
-/
namespace FromAxioms.HeatWords
open HeatInsertions Set Metric Complex Filter Asymptotics
open HeatBoundary (lower)
open scoped Topology InnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (F : HeatGenerator.Flow E) (U : Stone.Flow E)
  (b : ∀ s x, ‖F.T s x‖ ≤ ‖x‖)

def evolve (z : ℂ) : E →L[ℂ] E :=
  (U.U z.re).toLinearIsometry.toContinuousLinearMap.comp (F.T (-z.im))

include b in
theorem contraction (z : ℂ) (x : E) : ‖evolve F U z x‖ ≤ ‖x‖ := by
  change ‖U.U _ (F.T _ x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact b _ _

variable [CompleteSpace E] (e : Stone.generator U = HeatGenerator.H F)

include b e in
theorem mixed (p : ℂ × E) (h : p.1 ∈ lower) :
    (fun q : ℂ × E => evolve F U q.1 (q.2-p.2) - evolve F U p.1 (q.2-p.2))
      =o[𝓝 p] (fun q => q-p) := by
  have u : IsOpen lower := isOpen_lt continuous_im continuous_const
  obtain ⟨r,hr,a⟩ := isOpen_iff.mp u p.1 h
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [ball_mem_nhds p hr,ball_mem_nhds p (by positivity : 0 < c*r/2)]
    with q hq kq
  rw [mem_ball,dist_eq_norm] at hq kq
  have j : dist q.1 p.1 ≤ ‖q-p‖ := by rw [dist_eq_norm]; exact norm_fst_le (q-p)
  have k : ‖q.2-p.2‖ ≤ ‖q-p‖ := norm_snd_le (q-p)
  have m : MapsTo (incoming F U (q.2-p.2)) (ball p.1 r)
      (closedBall (incoming F U (q.2-p.2) p.1) (2*‖q.2-p.2‖)) := by
    intro z _
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (contraction F U b _ _) (contraction F U b _ _))
  have x := dist_le_div_mul_dist_of_mapsTo_ball ((in_diff F U b e _).mono a)
    m (mem_ball.mpr (j.trans_lt hq))
  rw [dist_eq_norm] at x
  exact x.trans (mul_le_mul ((div_le_iff₀ hr).mpr (by linarith only [k,kq])) j
    dist_nonneg hc.le)

include b e in
theorem joint (p : ℂ × E) (h : p.1 ∈ lower) :
    DifferentiableAt ℂ (fun q : ℂ × E => evolve F U q.1 q.2) p := by
  let A := fun q : ℂ × E => incoming F U p.2 q.1 + evolve F U p.1 (q.2-p.2)
  have u : IsOpen lower := isOpen_lt continuous_im continuous_const
  have d : DifferentiableAt ℂ A p :=
    (((in_diff F U b e _).differentiableAt (u.mem_nhds h)).comp p differentiableAt_fst).add
      ((evolve F U p.1).differentiableAt.comp p (differentiableAt_snd.sub_const _))
  refine ⟨fderiv ℂ A p,HasFDerivAt.of_isLittleO ?_⟩
  have l := (hasFDerivAt_iff_isLittleO.mp d.hasFDerivAt).add (mixed F U b e p h)
  convert l using 1
  funext q
  change evolve F U q.1 q.2 - evolve F U p.1 p.2 - _ =
    evolve F U q.1 p.2 + evolve F U p.1 (q.2-p.2) -
    (evolve F U p.1 p.2 + evolve F U p.1 (p.2-p.2)) - _ +
    (evolve F U q.1 (q.2-p.2) - evolve F U p.1 (q.2-p.2))
  simp only [map_sub]
  abel

variable {ι : Type}
abbrev Word (ι E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  List (ι × (E →L[ℂ] E))

/-- Read from right to left. Each insertion is followed by its labelled evolution. -/
def run (T : ι → E → E) (v : E) : Word ι E → E
  | [] => v
  | (i,B)::w => T i (B (run T v w))

def cost : Word ι E → ℝ
  | [] => 1
  | (_,B)::w => ‖B‖ * cost w

def vector (v : E) (w : Word ι E) (z : ι → ℂ) :=
  run (fun i => evolve F U (z i)) v w

def domain (ι : Type) := {z : ι → ℂ | ∀ i, z i ∈ lower}

omit [CompleteSpace E] in
include b in
theorem bound (v : E) (w : Word ι E) (z : ι → ℂ) :
    ‖vector F U v w z‖ ≤ cost w * ‖v‖ := by
  induction w with
  | nil => simp [vector,run,cost]
  | cons a w ih =>
    obtain ⟨i,B⟩ := a
    rw [cost,mul_assoc]
    exact (contraction F U b (z i) (B (vector F U v w z))).trans
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _)))

omit [CompleteSpace E] in
include b in
theorem continuous (v : E) (w : Word ι E) : Continuous (vector F U v w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    obtain ⟨i,B⟩ := a
    refine variable_vector (A := fun z : ι → ℂ => evolve F U (z i))
      (v := fun z => B (vector F U v w z)) ?_ ?_ (B.continuous.comp ih)
    · intro z x y
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact contraction F U b _ _
    · intro x
      exact (incoming_cont F U x).comp (continuous_apply i)

include b e in
theorem analytic [Fintype ι] (v : E) (w : Word ι E) :
    DifferentiableOn ℂ (vector F U v w) (domain ι) := by
  suffices ∀ z ∈ domain ι, DifferentiableAt ℂ (vector F U v w) z from
    fun z hz => (this z hz).differentiableWithinAt
  intro z hz
  induction w with
  | nil => exact differentiableAt_const _
  | cons a w ih =>
    obtain ⟨i,B⟩ := a
    have g : DifferentiableAt ℂ (fun y : ι → ℂ => (y i,B (vector F U v w y))) z :=
      (differentiableAt_apply i z).prodMk (B.differentiableAt.comp z ih)
    exact (joint F U b e (z i,B (vector F U v w z)) (hz i)).comp z g

omit [CompleteSpace E] in
theorem imaginary (v : E) (w : Word ι E) (s : ι → ℝ) :
    vector F U v w (fun i => -(s i:ℂ)*I) = run (fun i => F.T (s i)) v w := by
  unfold vector
  have h : (fun i x => evolve F U (-(s i:ℂ)*I) x) = (fun i x => F.T (s i) x) := by
    funext i x
    change U.U _ (F.T _ x) = _
    simp [U.zero]
  exact congrArg (fun T => run T v w) h

omit [CompleteSpace E] in
theorem real_time (v : E) (w : Word ι E) (s : ι → ℝ) :
    vector F U v w (fun i => (s i:ℂ)) = run (fun i => U.U (s i)) v w := by
  unfold vector
  have h : (fun i x => evolve F U (s i:ℂ) x) = (fun i x => U.U (s i) x) := by
    funext i x
    change U.U _ (F.T _ x) = _
    simp [F.zero]
  exact congrArg (fun T => run T v w) h

include b e in
/-- One jointly holomorphic vector interpolates the heat and unitary products.
The norm estimate holds up to every real face, with no ordering of the depths. -/
theorem continuation [Fintype ι] (v : E) (w : Word ι E) :
    ∃ V : (ι → ℂ) → E, Continuous V ∧ DifferentiableOn ℂ V (domain ι) ∧
      (∀ z, ‖V z‖ ≤ cost w * ‖v‖) ∧
      (∀ s : ι → ℝ, V (fun i => -(s i:ℂ)*I) = run (fun i => F.T (s i)) v w) ∧
      (∀ s : ι → ℝ, V (fun i => (s i:ℂ)) = run (fun i => U.U (s i)) v w) :=
  ⟨vector F U v w,continuous F U b v w,analytic F U b e v w,bound F U b v w,
    imaginary F U v w,real_time F U v w⟩

end
end FromAxioms.HeatWords
