import math.SchwingerBlocks
import physics.SchwingerFunctions

/-!
# Two groups of jointly tested insertions

Approximation by products must be uniform in the translation of the
second group. For each fixed translation the lattice mass of a shifted
integrable weight converges to the same integral. Consequently the mesh
threshold can depend on the translation while the limiting error does not.
-/
namespace Theory.SchwingerBlocks
open Filter Topology Finset MeasureTheory
open BulkDistribution (Plane Test point Φ)
open BulkState (state)
open QuarticLattice (Site spacing)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint sample mesh tensor)
open SchwingerFunctions (value)
open SchwingerApprox (Sums Local)
open PowerClustering (gauss)
noncomputable section

variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def M := 2 + |∫ x, ρ x|

theorem mpos : 0 < M := by unfold M; positivity

theorem shifted (a : Plane) :
    ∀ᶠ n in atTop, BulkCorrelations.Sample M (mesh n (fun z => ρ (z-a))) := by
  have b (z : Plane) : (1+‖z‖)^4 * |ρ (z-a)| ≤ (1+‖a‖)^4 := by
    rw [abs_of_pos (pos _),ρ,← div_eq_mul_inv,div_le_iff₀ (by positivity),← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have e := norm_add_le (z-a) a
    rw [sub_add_cancel] at e
    linarith only [e,mul_nonneg (norm_nonneg a) (norm_nonneg (z-a))]
  have c : Continuous (fun z => ρ (z-a)) := by
    unfold ρ
    fun_prop (disch := intro; positivity)
  have h := PlaneMesh.limit (F := fun _ i => ρ (point i - a)) (g := fun z => ρ (z-a))
    (by positivity : 0 ≤ (1+‖a‖)^4) (fun _ i => b (point i))
    (fun z => (c.tendsto z).comp (PlaneMesh.precise z))
  rw [integral_sub_right_eq_self ρ a] at h
  have u : (∫ x, ρ x) < M := by unfold M; linarith only [le_abs_self (∫ x, ρ x)]
  filter_upwards [h.eventually (gt_mem_nhds u)] with n hn
  refine ⟨fun i => mul_nonneg (sq_nonneg _) (pos _).le,fun i => ?_,le_of_lt hn⟩
  rw [mesh,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have d : 1 ≤ M := by unfold M; linarith only [abs_nonneg (∫ x, ρ x)]
  exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))) d

def ceiling (d : ℕ) := gauss ((M+M)*((M+M)+(M+M))) d
include ht in
theorem pair_mass (k l : ℕ) {L : Plane → Plane} (e : ∀ z, ‖L z‖ = ‖z‖) (a : Plane) :
    ∀ᶠ n in atTop, sample t n (pair (W (k := k)) (W (k := l)) L a) ≤ ceiling (k+l) := by
  let f z := ρ z + ρ (z-a)
  filter_upwards [shifted 0,shifted a] with n h g
  have p : BulkCorrelations.Sample (M+M) (mesh n f) := by
    simp only [sub_zero] at h
    have r (i : Site n) : mesh n f i = mesh n ρ i + mesh n (fun z => ρ (z-a)) i := by
      simp only [mesh,f,mul_add]
    refine ⟨fun i => ?_,fun i => ?_,?_⟩
    · rw [r]; exact add_nonneg (h.pos i) (g.pos i)
    · rw [r,add_mul]; exact add_le_add (h.cell i) (g.cell i)
    simp only [r,sum_add_distrib]
    exact add_le_add h.total g.total
  have u (x : Points (k+l)) :
      pair (W (k := k)) (W (k := l)) L a x ≤ tensor (fun _ => f) x := by
    rw [pair,W,W,tensor,Fin.prod_univ_add]
    refine mul_le_mul (prod_le_prod₀ (fun i _ => (pos _).le) (fun i _ => ?_))
      (prod_le_prod₀ (fun i _ => (pos _).le) (fun i _ => ?_))
      (prod_nonneg fun _ _ => (pos _).le) (prod_nonneg fun _ _ => add_nonneg (pos _).le (pos _).le)
    · have eq (z) : ρ (L z) = ρ z := by rw [ρ,e,ρ]
      rw [eq]; exact le_add_of_nonneg_right (pos _).le
    exact le_add_of_nonneg_left (pos _).le
  calc
    _ ≤ sample t n (tensor (fun _ : Fin (k+l) => f)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (u _) (by positivity)) (SchwingerGrowth.positive ht j)
    _ ≤ _ := by
      rw [SchwingerGrowth.factor ht]
      simp only [prod_const,card_univ,Fintype.card_fin]
      exact BulkCorrelations.powers ht p _

section
variable {F : Joint k} {G : Joint l} {f : ℕ → Points k → ℝ} {g : ℕ → Points l → ℝ}

include ht in
theorem errors (u : Fits F f) (v : Fits G g) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ m (L : Plane → Plane), (∀ x, ‖L x‖ = ‖x‖) →
      ∀ a, ∀ᶠ n in atTop, dist (sample t n (pair F G L a))
        (sample t n (pair (f m) (g m) L a)) ≤ e m := by
  obtain ⟨A,p,b⟩ := size G
  obtain ⟨B,q,c⟩ := u.bound
  let C (m : ℕ) := δ m * (A+B)
  refine ⟨fun m => C m * ceiling (k+l),by
    simpa only [zero_mul] using (small.mul_const (A+B)).mul_const (ceiling (k+l)),
    fun m L e a => ?_⟩
  have d := dpos m
  have z : 0 ≤ C m := mul_nonneg d.le (add_nonneg p q)
  have h (x : Points k) (y : Points l) :
      |F x * G y - f m x * g m y| ≤ C m * (W x * W y) := by
    rw [show F x * G y - f m x * g m y =
      (F x - f m x) * G y + f m x * (G y - g m y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add
      (mul_le_mul (u m x) (b y) (abs_nonneg _) (mul_nonneg d.le (wpos _).le))
      (mul_le_mul (c m x) (v m y) (abs_nonneg _) (mul_nonneg q (wpos _).le))).trans_eq
        (by unfold C; ring)
  filter_upwards [pair_mass ht k l e a] with n hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn z)
  rw [Real.dist_eq,sample,sample,sample,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have s := SchwingerGrowth.positive ht j
  have r : 0 ≤ (QuarticLattice.spacing n ^ 2)^(k+l) := by positivity
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg s,abs_of_nonneg r,
    ← mul_assoc,mul_left_comm (C m)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ _) r) s

end

variable {F U : Points k → ℝ} {G V : Points l → ℝ} {c d : ℝ}

include ht hs in
theorem pure (f : Fin k → Test) :
    Reads t (tensor (fun i => f i)) (state ht (∏ i, Φ ht (f i))) := by
  have h := SchwingerFunctions.products ht hs f (SchwingerFunctions.origin k)
  rw [SchwingerFunctions.at_origin] at h
  exact h
include ht hs in
theorem pure_pair (f : Fin k → Test) (g : Fin l → Test) (a : Plane) :
    Reads t (pair (tensor (fun i => f i)) (tensor (fun i => g i)) id a)
      (state ht ((∏ i, Φ ht (f i)) * ∏ j, Φ ht (BulkTransport.translate a (g j)))) := by
  have h := pure ht hs (Fin.append f (fun j => BulkTransport.translate a (g j)))
  rw [Fin.prod_univ_add] at h
  simp only [Fin.append_left,Fin.append_right] at h
  rw [tensor_pair]
  have e : (fun i => ⇑(Fin.append f (fun j => BulkTransport.translate a (g j)) i)) =
      Fin.append (fun i z => f i (id z)) (fun j z => g j (z-a)) := by
    funext i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> rfl
  rwa [e] at h

include ht in
theorem passes {P : Joint k} {f : ℕ → Points k → ℝ} (h : Fits P f)
    {r : ℕ → ℝ} (a : ∀ m, Reads t (f m) (r m)) : Tendsto r atTop (𝓝 (value t P)) := by
  have e := small.mul_const (PowerClustering.gauss 512 k)
  rw [zero_mul] at e
  refine (exchange (x := fun n => sample t n P)
    (y := fun m n => sample t n (f m)) e (fun m => ?_) a).2.2
  refine Eventually.of_forall fun n => ?_
  have u := SchwingerGrowth.domination ht (F := fun x => P x - f m x)
    (dpos m).le (fun x => (h m x).trans (mul_le_mul_of_nonneg_left (w_le x) (dpos _).le)) n
  simpa only [Real.dist_eq,sample,mul_sub,sub_mul,sum_sub_distrib] using u
include ht in
theorem paired {P : Joint k} {Q : Joint l} {f : ℕ → Points k → ℝ}
    {g : ℕ → Points l → ℝ} (u : Fits P f) (v : Fits Q g)
    {L : Plane → Plane} (e : ∀ z, ‖L z‖ = ‖z‖) (a : Plane)
    {r : ℕ → ℝ} (h : ∀ m, Reads t (pair (f m) (g m) L a) (r m)) :
    Reads t (pair P Q L a) (value t (pair P Q L a)) ∧
    Tendsto r atTop (𝓝 (value t (pair P Q L a))) := by
  obtain ⟨b,p,w⟩ := errors ht u v
  have y := exchange (x := fun n => sample t n (pair P Q L a))
    (y := fun m n => sample t n (pair (f m) (g m) L a)) p (fun m => w m L e a) h
  exact ⟨y.1,y.2.2⟩

end
end Theory.SchwingerBlocks
