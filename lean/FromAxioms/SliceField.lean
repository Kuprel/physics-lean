import FromAxioms.SliceMoments
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The field on a time slice

We use bounded continuous profiles, with physical test function
g(x)/(1+|x|)². This norm controls the sampling estimates and allows
a common domain for all time sections of a spacetime Schwartz test.
-/
namespace FromAxioms.SliceField
open QuarticLattice Finset SliceMoments
open BulkDistribution (coord weight wp cs Bounded)
open BulkState (algebra state)
open BulkTransport (Agree)
open SchwingerLimit (along refines)
open QuarticTori (sizes)
open PolynomialComparison (X)
open SmearFourth (E Weak)
open Filter Topology
noncomputable section
variable {n : ℕ} {t M : ℝ}

abbrev Profile := BoundedContinuousFunction ℝ ℝ
abbrev limit := along sizes

def sample (g : Profile) : Samples := fun _ j => weight (coord j) * g (coord j)

theorem bounded (g : Profile) : All ‖g‖ (sample g) := by
  intro n j
  rw [sample, abs_mul, abs_of_pos (wp _)]
  exact mul_le_mul_of_nonneg_left (by simpa using g.norm_coe_le_norm (coord j)) (wp _).le

variable (ht : Weak t)

def wall (i : Times) : Profile →ₗ[ℝ] algebra ht where
  toFun g := atRow ht i (bounded g)
  map_add' f g := by
    apply Subtype.ext
    funext n x
    change (atRow ht i (bounded (f+g))).val n x =
      (atRow ht i (bounded f)).val n x + (atRow ht i (bounded g)).val n x
    simp [read_row, SliceEnergy.row, sample, mul_add, add_mul, sum_add_distrib]
  map_smul' a f := by
    apply Subtype.ext
    funext n x
    change (atRow ht i (bounded (a • f))).val n x = a * (atRow ht i (bounded f)).val n x
    rw [read_row, read_row, SliceEnergy.row, SliceEnergy.row, mul_left_comm a]
    apply congrArg (spacing n * ·)
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp [sample]
    ring

theorem wall_read (i : Times) (g : Profile) (n : ℕ) (x : Space n) :
    (wall ht i g).val n x = spacing n * ∑ j, sample g n j * x (i n,j) :=
  read_row ht i (bounded g) n x

def field (s : ℝ) := wall ht (BulkTransport.round s)

theorem field_read (s : ℝ) (g : Profile) (n : ℕ) (x : Space n) :
    (field ht s g).val n x =
      spacing n * ∑ j, sample g n j * x (BulkTransport.round s n,j) :=
  wall_read ht _ _ _ _

theorem moment_bound (s : ℝ) (g : Profile) (k : ℕ) :
    state ht ((field ht s g ^ k)^2) ≤ moment t ‖g‖ k :=
  moments ht _ (bounded g) k

theorem eval_sub (i j : Times) (g : Profile) (n : ℕ) :
    BulkState.eval ht ((wall ht i g - wall ht j g)^2) n ≤
      J t ‖g‖ (coord (i n) - coord (j n)) := by
  have a (x : Space n) :
      ((wall ht i g - wall ht j g)^2 : algebra ht).val n x =
        X (SliceEnergy.coeff (i n) (sample g n) - SliceEnergy.coeff (j n) (sample g n)) x ^ 2 := by
    change ((atRow ht i (bounded g)).val n x - (atRow ht j (bounded g)).val n x)^2 = _
    rw [read, read, X, X, X, ← sum_sub_distrib]
    simp only [Pi.sub_apply, sub_mul]
  rw [BulkState.eval, funext a]
  exact increment ht (bounded g n) _ _

theorem spatial (i : Times) (g : Profile) : state ht ((wall ht i g)^2) ≤ K t ‖g‖ := by
  apply le_of_tendsto (BulkState.tendsto ht _)
  refine Eventually.of_forall fun n => ?_
  change E t (fun x => (atRow ht i (bounded g)).val n x ^ 2) ≤ _
  simp_rw [read]
  exact single ht (bounded g n) _

theorem approx (s : ℝ) :
    Tendsto (fun n => coord (BulkTransport.round s n)) limit (𝓝 s) :=
  (BulkTransport.approx s).mono_left (refines _)

theorem time {i j : Times} {s r : ℝ}
    (hi : Tendsto (fun n => coord (i n)) limit (𝓝 s))
    (hj : Tendsto (fun n => coord (j n)) limit (𝓝 r)) (g : Profile) :
    state ht ((wall ht i g - wall ht j g)^2) ≤ J t ‖g‖ (s-r) :=
  le_of_tendsto_of_tendsto (BulkState.tendsto ht _)
    (((continuous_J t ‖g‖).tendsto _).comp (hi.sub hj))
    (Eventually.of_forall (eval_sub ht i j g))

theorem agree {i : Times} {s : ℝ}
    (hi : Tendsto (fun n => coord (i n)) limit (𝓝 s)) (g : Profile) :
    Agree ht (wall ht i g) (field ht s g) := by
  apply BulkTransport.replace ht
  apply le_antisymm _ (BulkState.positive ht _)
  simpa only [field,sub_self,J_zero] using! time ht hi (approx s) g

theorem changing {g : Samples} (h : All M g) (i : Times) (f : Profile)
    {δ : ℕ → ℝ} (d : Tendsto δ limit (𝓝 0))
    (b : ∀ᶠ n in limit, Bound (δ n) (g n - sample f n)) :
    Agree ht (atRow ht i h) (wall ht i f) := by
  apply BulkTransport.replace ht
  apply le_antisymm _ (BulkState.positive ht _)
  have a : Tendsto (fun n => K t (δ n)) limit (𝓝 0) := by
    simpa only [K_zero,Function.comp_def] using! ((continuous_K t).tendsto _).comp d
  apply le_of_tendsto_of_tendsto (BulkState.tendsto ht _) a
  filter_upwards [b] with n hn
  have e (x : Space n) : (atRow ht i h).val n x - (atRow ht i (bounded f)).val n x =
      X (SliceEnergy.coeff (i n) (g n - sample f n)) x := by
    rw [read_row, read_row]
    change _ = (SliceEnergy.coeff (i n) (g n - sample f n)) ⬝ᵥ (fun p => x p)
    rw [SliceEnergy.dot]
    simp only [SliceEnergy.row, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub]
  change E t (fun x => ((atRow ht i h).val n x - (atRow ht i (bounded f)).val n x)^2) ≤ _
  simp_rw [e]
  exact single ht hn _

theorem both {g : Samples} (h : All M g) (i : Times) {s : ℝ}
    (hi : Tendsto (fun n => coord (i n)) limit (𝓝 s)) (f : Profile)
    {δ : ℕ → ℝ} (d : Tendsto δ limit (𝓝 0))
    (b : ∀ᶠ n in limit, Bound (δ n) (g n - sample f n)) :
    Agree ht (atRow ht i h) (field ht s f) :=
  fun a => (changing ht h i f d b a).trans (agree ht hi f a)

variable {Y : Type} [TopologicalSpace Y]

theorem bounded_field {g : Y → Profile} (p : Continuous g) (s : Y → ℝ) :
    Bounded ht (fun y => field ht (s y) (g y)) :=
  fun k => ⟨_, (continuous_moment t k).comp p.norm, fun _ => moment_bound ht _ _ k⟩

theorem small_aux {F : Y → algebra ht} (u : Bounded ht F) (x : Y) (A : Y → algebra ht)
    (k : Y → ℝ) (h : Tendsto k (𝓝 x) (𝓝 0)) (b : ∀ y, state ht ((A y)^2) ≤ k y) :
    Tendsto (fun y => state ht (A y * F y)) (𝓝 x) (𝓝 0) := by
  obtain ⟨p,hp,c⟩ := u 1
  simp only [pow_one] at c
  have q : Tendsto (fun y => Real.sqrt (k y * p y)) (𝓝 x) (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using (h.mul (hp.tendsto x)).sqrt
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ q
  intro y
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (cs ht _ _).trans (mul_le_mul (b y) (c y) (BulkState.positive ht _)
    ((BulkState.positive ht _).trans (b y)))

theorem small {F : Y → algebra ht} (u : Bounded ht F) (x : Y) {s : Y → ℝ}
    {g : Y → Profile} (p : Continuous s) (q : Continuous g) :
    Tendsto (fun y => state ht ((field ht (s y) (g y) - field ht (s x) (g x)) * F y))
      (𝓝 x) (𝓝 0) := by
  have a := small_aux ht u x (fun y => field ht (s y) (g y - g x))
    (fun y => K t ‖g y - g x‖) (by
      simpa only [Function.comp_def, Pi.sub_apply, sub_self, norm_zero, K_zero] using!
        ((continuous_K t).comp (q.sub (continuous_const (y := g x))).norm).tendsto x)
    (fun _ => spatial ht _ _)
  have b := small_aux ht u x (fun y => field ht (s y) (g x) - field ht (s x) (g x))
    (fun y => J t ‖g x‖ (s y - s x)) (by
      simpa only [Function.comp_def, Pi.sub_apply, sub_self, J_zero] using!
        ((continuous_J t ‖g x‖).comp (p.sub (continuous_const (y := s x)))).tendsto x)
    (fun y => time ht (approx (s y)) (approx (s x)) _)
  have c := a.add b
  simp only [zero_add] at c
  apply c.congr
  intro y
  rw [map_sub, ← map_add, ← add_mul, sub_add_sub_cancel]

end
end FromAxioms.SliceField
